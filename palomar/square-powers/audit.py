#!/usr/bin/env python3
"""Check this bundle offline with Python 3. No code from the bundle is executed.

This is a textual consistency test for this project's layout. It does not
authenticate receipts, elaborate Lean code or run Comparator or Nanoda.
"""

import json
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
TARGETS = "binary_copies edge_copies quantitative edge_gap binary_gap code_iff six_labels".split()
DEFS = "Mat Small pt score act Words grouped W images swapMat bell edgeSum ratio diff selectWords leftCode rightCode".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    return (ROOT / name).read_bytes().decode("utf-8")


def full_names(names):
    return ["SquarePower." + name for name in names]


def check_interface(challenge, solution):
    config = json.loads(read("comparator.json"))
    require(config["challenge_module"] == "Challenge" and
            config["solution_module"] == "Solution", "Wrong Comparator modules")
    require(config["theorem_names"] == full_names(TARGETS), "Wrong Comparator targets")
    require(config["definition_names"] == [], "Wrong Comparator definitions")
    require(config["enable_nanoda"] is True, "Nanoda disabled in config")
    require(sorted(config["permitted_axioms"]) == sorted(AXIOMS), "Wrong axiom policy")

    for source in (challenge, solution):
        require(re.findall(r"^namespace (.*)$", source, re.M) == ["SquarePower"],
                "Unexpected namespace")
        require("open scoped Matrix.Norms.L2Operator\n" in
                source.split("theorem quantitative ", 1)[0], "Missing norm scope")
    require(re.findall(r"^theorem (\w+)", challenge, re.M) == TARGETS,
            "Unexpected Challenge theorems")
    require(re.findall(r"^(?:def|abbrev) (\w+)", challenge, re.M) == DEFS,
            "Unexpected Challenge definitions")
    require(len(re.findall(r"\bsorry\b", challenge)) == 7, "Expected seven Challenge holes")
    require(not re.search(r"\bsorry\b|^\s*(?:axiom|admit)\b", solution, re.M),
            "Solution placeholder")
    # Definitions and statement continuations in this bundle are indented.
    for name in DEFS:
        pattern = rf"^(?:def|abbrev) {name}\b.*(?:\n .*)*"
        expected = re.findall(pattern, challenge, re.M)
        require(len(expected) == 1 and expected == re.findall(pattern, solution, re.M),
                f"Definition mismatch for {name}")
    for name in TARGETS:
        pattern = rf"^theorem {name}\b.*(?:\n .*)*"
        block = re.search(pattern, challenge, re.M).group()
        header, sep, body = block.partition(" := by\n")
        require(sep and body == "  sorry", f"Unexpected Challenge proof for {name}")
        proof = re.search(pattern, solution, re.M)
        require(proof and proof.group().startswith(header + sep),
                f"Statement mismatch for {name}")


def check_receipt(filename, source, declarations):
    data = json.loads(read("receipts/" + filename))
    require(data["okay"] is True and data["failed_declarations"] == [],
            f"{filename} reports failure")
    require(data["info"]["environment"] == "lean-4.36.0", f"{filename} Lean version")
    require(data["content"] in (source, source + "\n"), f"{filename} source mismatch")
    for channel in ("lean_messages", "tool_messages"):
        messages = data[channel]
        require(messages["errors"] == [] and messages["warnings"] == [],
                f"{filename} has {channel} diagnostics")
    infos = data["lean_messages"]["infos"]
    require(len(infos) == 55, f"{filename} needs 55 axiom reports")
    for name, message in zip(declarations, infos):
        match = re.fullmatch(
            r"-:\d+:\d+-\d+:\d+: info: '([^']+)' depends on axioms: \[([^\]]+)\]\n?",
            message)
        require(match and match[1] == name, f"{filename} missing report for {name}")
        require(sorted(match[2].split(", ")) == sorted(AXIOMS),
                f"{filename} unexpected axiom list for {name}")


def main():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Lean version")
    source = read("Solution.lean")
    check_interface(read("Challenge.lean"), source)
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    theorems = full_names(re.findall(r"^theorem (\w+)", source, re.M))
    require(len(set(names)) == 55 and names == theorems and len(names) == 55,
            "Expected exactly one axiom query for each of 55 theorems")
    for filename in ("check.json", "verify.json"):
        check_receipt(filename, source, names)
    print("PASS  Both Lean 4.36.0 receipts match Solution.lean with no errors or warnings.")
    print("PASS  Each receipt lists only propext, Classical.choice and Quot.sound for 55 theorems.")
    print("PASS  Seven theorem statements and 17 explicit definitions agree. Only the Challenge has seven holes.")
    print("Offline consistency only. Receipt authenticity and independent proof replay remain unchecked.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        sys.exit(f"FAIL  {error}")

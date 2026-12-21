#!/usr/bin/env python3
"""Compare a local Lean project with previously reviewed preflight evidence."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys


BUNDLED_PIN = "5a0936d47459711b67a92bd1111e03e2dd19b2f6850f5ad351dc34c1f0c762ec"
NOTICE = ("Offline file comparison only. The checker does not run Lean, authenticate "
          "the saved reports or query Palomar. Registration refers to a historical commit.")
FIELDS = {
    "challenge": "Challenge.lean", "solution": "Solution.lean",
    "comparator": "comparator.json", "formalization": "formalization.yaml",
    "lakefile": "lakefile.toml", "lake_manifest": "lake-manifest.json",
}
REPORTS = ("receipts/preflight.json", "receipts/mechanical-report.json")
KERNELS = {"con-ron", "nanoda"}
MAX_BYTES = 16 * 1024 * 1024
ERRORS = (ValueError, OSError, KeyError, TypeError, AttributeError, RecursionError)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decode(data):
    def unique(pairs):
        obj = dict(pairs)
        require(len(pairs) == len(obj), "duplicate JSON key")
        return obj
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def read(path):
    require(path.is_file(), "expected a regular file")
    with path.open("rb") as stream:
        data = stream.read(MAX_BYTES + 1)
    require(len(data) <= MAX_BYTES, "file exceeds 16 MiB")
    return data


def directory(root, relative):
    """Accept only simple repository-relative directories on a static checkout."""
    path = root
    if relative != ".":
        for part in relative.split("/"):
            require(re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*", part),
                    "unsafe directory component")
            path = path / part
            require(not path.is_symlink(), "symlink in project path")
    return path


def artifact(folder, name):
    # Filenames come from the internal allowlist, never from a receipt.
    path = folder / name
    require(not path.parent.is_symlink() and not path.is_symlink(),
            "symlink in evidence path")
    if not path.exists():
        raise FileNotFoundError(name)
    return read(path)


def project_fields(pid, names):
    """Allow only the default comparator or a basename derived from a validated id."""
    require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9.-]*", pid), "invalid project id")
    paths = [p for p in ("comparator.json", pid + ".comparator.json") if p in names]
    require(len(paths) == 1, "expected one comparator configuration for " + pid)
    return {**FIELDS, "comparator": paths[0]}


def inspect(data, receipt, fields):
    """Summarize internally consistent *reported* checks, without assigning trust."""
    report = decode(data[receipt])
    require(report["status"] == "pass" and report["errors"] == [],
            "stored preflight did not pass cleanly")
    attempts = report["kernel_attempts"]
    require(len(attempts) == 2 and {k["name"] for k in attempts} == KERNELS and
            all(k["status"] == "accepted" and k["exit_code"] == 0 for k in attempts),
            "expected accepted con-ron and nanoda attempts")
    for field, name in fields.items():
        ref = report[field]
        require(ref["path"] == name and ref["sha256"] == digest(data[name]),
                "receipt does not match " + name)
    require(report["lean_toolchain_path"] == "lean-toolchain" and
            data["lean-toolchain"].decode().strip() == report["lean_toolchain"],
            "toolchain mismatch")
    cfg = decode(data[fields["comparator"]])
    names = cfg["theorem_names"]
    require(isinstance(names, list) and names and
            all(isinstance(n, str) and n.strip() for n in names) and
            len(names) == len(set(names)), "invalid or duplicate theorem names")
    for key in ("theorem_names", "definition_names", "permitted_axioms",
                "challenge_module", "solution_module"):
        require(cfg[key] == report["comparator"][key], "comparator differs at " + key)
    source = report["source"]
    require(re.fullmatch(r"[\w-]+/[\w-][\w.-]*", source["repository"], re.ASCII)
            and re.fullmatch(r"[0-9a-f]{40}", source["commit"]), "invalid source reference")
    return {"repository": source["repository"], "commit": source["commit"],
            "theorem_names": names, "sha256": {k: digest(v) for k, v in data.items()}}


def identity(spec):
    name, sep, relative = spec.partition("=")
    require(sep and re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9.-]*", name),
            "use a short project id followed by = and the relative folder")
    return name, relative


def prepare(root, specs):
    projects = []
    for spec in specs:
        name, relative = identity(spec)
        folder = directory(root, relative)
        require(not (folder / "receipts").is_symlink(), "symlink in evidence path")
        reports = [f for f in REPORTS if (folder / f).exists()]
        require(len(reports) == 1, "expected exactly one supported report for " + name)
        receipt = reports[0]
        choices = ("comparator.json", name + ".comparator.json")
        fields = project_fields(name, [p for p in choices if (folder / p).exists()])
        data = {f: artifact(folder, f) for f in [*fields.values(), "lean-toolchain", receipt]}
        projects.append({"id": name, "path": relative, "receipt": receipt, **inspect(data, receipt, fields)})
    require(len({x["id"] for x in projects}) == len({x["path"] for x in projects}) == len(projects),
            "duplicate project id or location")
    return {"schema": 1, "projects": projects}


def record_url(project):
    # A registration can be supplied only in the separately pinned baseline.
    if "registration" not in project:
        return None
    r = project["registration"]
    require(r["repository"] == project["repository"] and r["commit"] == project["commit"]
            and re.fullmatch(r"PALOMAR-\d{4}-\d\d-\d\d-\d{6}", r["id"], re.ASCII)
            and type(r["version"]) is int and r["version"] > 0, "registration mismatch")
    return f"https://palomar-registry.org/entry.html?id={r['id']}&version={r['version']}"


def compare(root, project):
    pid = project["id"]
    fields = project_fields(pid, project["sha256"])
    receipt = project["receipt"]
    require(receipt in REPORTS and
            set(project["sha256"]) == {*fields.values(), "lean-toolchain", receipt},
            "unexpected evidence layout")
    result = {"id": pid, "state": "failed", "files": {}, "issues": []}
    data = {}
    try:
        folder = directory(root, project["path"])
        for name, pinned in project["sha256"].items():
            try:
                data[name] = artifact(folder, name)
                state = "matched" if digest(data[name]) == pinned else "changed"
            except FileNotFoundError:
                state = "missing"
            except (ValueError, OSError):
                state = "failed"
            result["files"][name] = state
            if state != "matched":
                result["issues"].append(name + " " + state)
        for failure in ("failed", "missing", "changed"):
            if failure in result["files"].values():
                result["state"] = failure
                return result
        summary = inspect(data, receipt, fields)
        require(all(project[k] == value for k, value in summary.items()), "metadata mismatch")
        lab = project.get("lab_url")
        require(lab is None or re.fullmatch(r"https://[A-Za-z0-9.-]+/[A-Za-z0-9_./-]*", lab),
                "unsafe lab link")
        result.update(registration_url=record_url(project), lab_url=lab,
                      commit=summary["commit"], repository=summary["repository"],
                      selected_statements=len(summary["theorem_names"]),
                      reported_kernels=sorted(KERNELS), state="matched")
    except ERRORS:
        result["issues"].append("malformed evidence or unsafe project path")
    return result


def check(root, baseline, pin):
    raw = read(baseline)
    require(pin == digest(raw), "baseline digest does not match the trusted pin")
    obj = decode(raw)
    projects = obj["projects"]
    require(obj["schema"] == 1 and isinstance(projects, list) and projects and
            len({p["id"] for p in projects}) == len({p["path"] for p in projects})
            == len(projects), "invalid project list")
    rows = [compare(root, p) for p in projects]
    matched = [r for r in rows if r["state"] == "matched"]
    return {"schema": 1, "baseline_sha256": pin, "scope": NOTICE,
            "ok": len(matched) == len(rows), "projects": rows,
            "matched_projects": len(matched),
            "matched_files": sum(v == "matched" for r in rows for v in r["files"].values()),
            "selected_statements": sum(r["selected_statements"] for r in matched)}


def markdown(report):
    lines = ["# Lean evidence comparison", "", NOTICE, ""]
    if "error" in report:
        return "\n".join(lines + ["Comparison failed. " + report["error"]])
    lines += [f"{report['matched_projects']} of {len(report['projects'])} projects match "
              f"the baseline. Matching projects cover {report['selected_statements']} selected statements.",
              "", "| Project | Files | Statements | Evidence |", "| --- | --- | ---: | --- |"]
    for r in report["projects"]:
        label = r["id"]
        evidence = ", ".join(r["issues"])
        if r["state"] == "matched":
            source = f"https://github.com/{r['repository']}/tree/{r['commit']}"
            label = f"[{label}]({source})"
            evidence = "Stored preflight"
            if r["registration_url"]:
                evidence += f" · [Palomar]({r['registration_url']})"
            if r["lab_url"]:
                evidence += f" · [Lab]({r['lab_url']})"
        lines.append(f"| {label} | {r['state']} | {r.get('selected_statements', '—')} | {evidence} |")
    return "\n".join(lines + ["", f"Baseline SHA-256 `{report['baseline_sha256']}`"])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    subs = cli.add_subparsers(dest="mode", required=True)
    build = subs.add_parser("prepare", help="write an unreviewed candidate to stdout")
    build.add_argument("root", type=Path)
    build.add_argument("--project", metavar="ID=FOLDER", action="append", required=True)
    run = subs.add_parser("check", help="compare files to a pinned baseline")
    run.add_argument("root", type=Path)
    run.add_argument("--baseline", type=Path)
    run.add_argument("--pin")
    run.add_argument("--format", choices=["json", "markdown"], default="markdown")
    args = cli.parse_args()
    if args.mode == "prepare":
        try:
            raw = (json.dumps(prepare(args.root, args.project), indent=2) + "\n").encode()
        except ERRORS:
            sys.exit("Cannot prepare candidate. Check project layout, digests and report fields.")
        sys.stdout.buffer.write(raw)
        print("Unreviewed candidate SHA-256 " + digest(raw), file=sys.stderr)
        return 0
    try:
        require(bool(args.baseline) == (args.pin is not None), "supply both baseline and pin")
        report = check(args.root, args.baseline or Path(__file__).with_name("baseline.json"),
                       BUNDLED_PIN if args.pin is None else args.pin)
    except ERRORS:
        report = {"schema": 1, "ok": False, "state": "failed", "scope": NOTICE,
                  "error": "Check the baseline, trusted digest and required fields."}
    print(json.dumps(report, indent=2) if args.format == "json" else markdown(report))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

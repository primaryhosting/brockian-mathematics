"""Local Lean 4.32.0 replay. Run under lake env. Does not contact AXLE."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
flat = HERE / "BrockianRHConverseExpanded.lean"
source = flat if flat.exists() else HERE / "RHConverseBrockianSystem.lean"
root = HERE if flat.exists() else HERE.parents[1]
lint = root / "scripts/no_theater_lint.py"
module = source.stem
data = source.read_text(encoding="utf-8")
ref = "Brockian.RiemannScaffold."
allow = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, env=None):
    cmd = subprocess.run(args, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, env=env)
    print(cmd.stdout, end="", flush=True)
    require(cmd.returncode == 0, f"command failed ({args[0]})")
    return cmd.stdout


def declarations():
    scope = []
    for line in data[data.index("# The zero-indexed diagonal operator"):].splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif line.startswith("end "):
            require(scope.pop() == line.split()[1], "namespace mismatch")
        elif m := re.match(r"^theorem (\w+)\b", line):
            yield ".".join(scope + [m[1]])
    require(not scope, "unclosed namespace")


def main():
    require(lint.is_file(), "missing lint script")
    print(source.name, hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
    require("version 4.32.0," in run("lean", "--version"), "use the pinned Lean version")
    require(not re.search(r"\b(sorry|admit|axiom|native_decide|maxHeartbeats)\b", data),
            "unexpected proof escape or option")
    require("0 findings, 0 blocking" in run(sys.executable, str(lint), str(source),
                                           "--closed", module), "lint findings")
    names = list(declarations())
    require(len(names) == 59, "unexpected public theorem count, review the audit list")
    names.extend([ref + "canonicalSystem", ref + "RH_of_BrockianSystem"])
    with tempfile.TemporaryDirectory() as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp, env.get("LEAN_PATH", "")])
        olean = Path(tmp) / (module + ".olean")
        log = run("lean", "-j3", "-DautoImplicit=false", "-R", str(HERE),
                  "-o", str(olean), str(source), env=env)
        require("warning:" not in log, "unexpected Lean warning")
        run("leanchecker", "--verbose", module, env=env)
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(f"import {module}\n" + """
open Brockian.RiemannScaffold
example : _root_.RiemannHypothesis →
    Nonempty (BrockianSystem (lp (fun _ : NontrivialZero => ℂ) 2)) :=
  brockianSystem_of_riemannHypothesis
example : Nonempty (BrockianSystem (lp (fun _ : NontrivialZero => ℂ) 2)) ↔
    _root_.RiemannHypothesis := nonempty_brockianSystem_iff_riemannHypothesis
""" + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
        result = run("lean", "-j3", "-DautoImplicit=false", "-R", tmp, str(audit), env=env)
        reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result))
        for n in re.findall(r"'([^']+)' does not depend on any axioms", result):
            reports[n] = ""
        require(set(names) == set(reports), "incomplete axiom check")
        for n, report in reports.items():
            require({a.strip() for a in report.split(",") if a.strip()} <= allow,
                    f"unexpected dependency in {n}")
        print(f"PASS  {len(names)-2} public theorems, constructor and original implication.")
        print("Both target types match. Local replay only. AXLE is separate.")


if __name__ == "__main__":
    main()

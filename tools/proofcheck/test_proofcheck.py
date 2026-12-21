"""Exercise the CLI on an isolated synthetic project. No Lean invocation."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


CLI = Path(__file__).resolve().with_name("proofcheck.py")


def pin(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class EvidenceTests(unittest.TestCase):
    def invoke(self, *args, success=True):
        proc = subprocess.run([sys.executable, "-I", str(CLI), *args],
                              cwd=self.root, capture_output=True)
        self.assertEqual(proc.returncode, 0 if success else 1, proc.stderr)
        return proc.stdout

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.folder = self.root / "external"
        self.receipt = self.folder / "receipts/preflight.json"
        self.receipt.parent.mkdir(parents=True)
        cfg = {"challenge_module": "Challenge", "solution_module": "Solution",
               "definition_names": [], "permitted_axioms": [], "theorem_names": ["Demo.zero"]}
        self.report = {
            "source": {"repository": "example/sample", "commit": "a" * 40},
            "status": "pass", "errors": [], "lean_toolchain_path": "lean-toolchain",
            "lean_toolchain": "leanprover/lean4:v4.36.0",
            "kernel_attempts": [{"name": k, "status": "accepted", "exit_code": 0}
                                for k in ("con-ron", "nanoda")],
            # Another service's registration claim must never propagate into a candidate.
            "registration": {"id": "PALOMAR-2026-12-20-000153"}
        }
        for field, name in [("challenge", "Challenge.lean"), ("solution", "Solution.lean"),
                            ("comparator", "comparator.json"), ("lakefile", "lakefile.toml"),
                            ("lake_manifest", "lake-manifest.json"),
                            ("formalization", "formalization.yaml")]:
            path = self.folder / name
            path.write_text(json.dumps(cfg) if field == "comparator" else "test fixture")
            self.report[field] = {"path": name, "sha256": pin(path)}
        self.report["comparator"].update(cfg)
        (self.folder / "lean-toolchain").write_text(self.report["lean_toolchain"])
        self.receipt.write_text(json.dumps(self.report))
        self.base = self.root / "snapshot.json"
        self.base.write_bytes(self.prepare())
        self.trusted = pin(self.base)

    def prepare(self, **kw):
        return self.invoke("prepare", ".", "--project", "demo=external", **kw)

    def check(self, ok=True, fmt="json"):
        output = self.invoke("check", ".", "--baseline", str(self.base), "--pin", self.trusted,
                             "--format", fmt, success=ok)
        if fmt == "markdown":
            return output.decode()
        result = json.loads(output)
        self.assertEqual(result["ok"], ok)
        return result

    def test_external_success_without_registration(self):
        self.assertNotIn("registration", json.loads(self.base.read_bytes())["projects"][0])
        result = self.check()
        self.assertEqual(result["matched_files"], 8)
        self.assertEqual(result["selected_statements"], 1)
        self.assertIsNone(result["projects"][0]["registration_url"])
        self.assertIn("example/sample/tree/", self.check(fmt="markdown"))

    def test_named_comparator_and_tamper(self):
        config = self.folder / "demo.comparator.json"
        (self.folder / "comparator.json").rename(config)
        self.report["comparator"]["path"] = config.name
        self.receipt.write_text(json.dumps(self.report))
        self.base.write_bytes(self.prepare())
        self.trusted = pin(self.base)
        self.assertEqual(self.check()["matched_files"], 8)
        config.write_text("{}")
        self.assertEqual(self.check(False)["projects"][0]["state"], "changed")

    def test_ambiguous_or_unrelated_comparator(self):
        named = self.folder / "demo.comparator.json"
        named.write_bytes((self.folder / "comparator.json").read_bytes())
        self.prepare(success=False)
        (self.folder / "comparator.json").unlink()
        named.rename(self.folder / "other.comparator.json")
        self.prepare(success=False)

    def test_changed_files_lose_status(self):
        for name in ("Solution.lean", "comparator.json", "receipts/preflight.json", "lean-toolchain"):
            with self.subTest(name=name):
                path = self.folder / name
                data = path.read_bytes()
                path.write_bytes(data + b" ")
                row = self.check(False)["projects"][0]
                self.assertEqual(row["state"], "changed")
                self.assertEqual(row["files"][name], "changed")
                self.assertNotIn("registration_url", row)
                self.assertNotIn("reported_kernels", row)
                path.write_bytes(data)

    def test_missing_file(self):
        self.receipt.unlink()
        self.assertEqual(self.check(False)["projects"][0]["state"], "missing")

    def test_changed_baseline(self):
        self.base.write_bytes(self.base.read_bytes() + b" ")
        self.assertEqual(self.check(False)["state"], "failed")

    def test_bad_report(self):
        self.report["kernel_attempts"][1]["status"] = "rejected"
        self.receipt.write_text(json.dumps(self.report))
        self.prepare(success=False)
        self.receipt.write_text('{"status":"pass","status":"pass"}')
        self.prepare(success=False)

    def test_registration_bound_to_commit(self):
        obj = json.loads(self.base.read_bytes())
        obj["projects"][0]["registration"] = {
            "repository": "example/sample", "commit": "b" * 40,
            "id": "PALOMAR-2026-12-20-000153", "version": 1}
        self.base.write_text(json.dumps(obj))
        self.trusted = pin(self.base)
        self.assertEqual(self.check(False)["projects"][0]["state"], "failed")

    def test_path_escape(self):
        self.invoke("prepare", ".", "--project", "demo=../external", success=False)
        if sys.platform == "win32":
            self.skipTest("Windows symlink permissions vary")
        path = self.folder / "Solution.lean"
        path.rename(self.root / "elsewhere")
        path.symlink_to(self.root / "elsewhere")
        self.assertEqual(self.check(False)["projects"][0]["state"], "failed")
        self.prepare(success=False)


if __name__ == "__main__":
    unittest.main()

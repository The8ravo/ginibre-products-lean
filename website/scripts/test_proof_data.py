"""A stale or incomplete record must never turn the verification badge green."""
import copy
import hashlib
from pathlib import Path
import tempfile
import unittest

from build_proof_data import (INCREMENTAL_AUDIT_TARGETS, build, certificate_matches,
                              incremental_certificate_matches, publish_verification_downloads)
from generate_paper import lean_declarations
import json


class SourceIndexTests(unittest.TestCase):
    def test_comments_and_punctuated_names_keep_exact_declarations(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "GinibreProducts").mkdir()
            (root / "Audit.lean").write_text("import GinibreProducts\n", encoding="utf-8")
            (root / "GinibreProducts.lean").write_text("import GinibreProducts.Main\n", encoding="utf-8")
            text = """namespace GinibreProducts
/- A source-index trap, with a nested comment /- nested -/.
class marks. This is prose, not a declaration.
namespace Incorrect
-/
theorem mainTheorem : True := True.intro
theorem mainSupremum : True := True.intro
theorem traceLetters_getElem?_block : True := True.intro
def value! : Nat := 1
end GinibreProducts
"""
            source = root / "GinibreProducts/Main.lean"
            source.write_text(text, encoding="utf-8")
            output = root / "generated"
            commit = "0123456789abcdef" * 2 + "01234567"
            build(root, output, repository_commit=commit)
            data = json.loads((output / "proof-data.json").read_text(encoding="utf-8"))
            self.assertEqual(data["repository"]["commit"], commit)
            declarations = next(m for m in data["modules"] if m["name"] == "GinibreProducts.Main")["declarations"]
            self.assertEqual([d["name"] for d in declarations], [
                "GinibreProducts.mainTheorem", "GinibreProducts.mainSupremum",
                "GinibreProducts.traceLetters_getElem?_block", "GinibreProducts.value!"])
            self.assertEqual([d["line"] for d in declarations], [6, 7, 8, 9])
            self.assertEqual(data["stats"]["declarations"], 4)
            selected = lean_declarations(source)
            self.assertEqual(selected["traceLetters_getElem?_block"]["qualifiedName"], "GinibreProducts.traceLetters_getElem?_block")
            self.assertEqual(selected["value!"]["qualifiedName"], "GinibreProducts.value!")


class CertificateTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        paths = ["CheckProject.ps1", "CheckLean.ps1", "lean-toolchain", "lakefile.toml",
                 "lake-manifest.json", "verification/VerifyAxiomAudit.ps1",
                 "verification/CheckMainClosure.ps1", "verification/BuildLean.py",
                 "verification/build.log", "verification/audit.log"]
        hashes = {}
        for relative in paths:
            path = self.root / relative
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(relative.encode())
            hashes[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
        source = b"theorem example : True := True.intro\n"
        source_hash = hashlib.sha256(source).hexdigest()
        self.modules = [{"name": "Example", "path": "Example.lean", "sha256": source_hash}]
        self.receipt = {
            "status": "verified", "compilerExitCode": 0,
            "mainTheoremProved": True, "mainSupremumProved": True,
            "sourceClosureFreshlyBuilt": True, "auditedClosedTargets": 2,
            "modulesVerified": 1, "mathlibTrackedTreeClean": True,
            "mathlibRevision": "520045ab14e26149ee970e2e617ca04b09bde5d6",
            "permittedAxioms": ["propext", "Classical.choice", "Quot.sound"],
            "artifacts": [{"module": "Example", "source": "Example.lean", "sourceSha256": source_hash.upper()}],
            "tools": [{"path": p, "sha256": hashes[p].upper()} for p in paths[:8]],
            "buildLog": paths[8], "buildLogSha256": hashes[paths[8]],
            "auditLog": paths[9], "auditLogSha256": hashes[paths[9]],
        }

    def test_complete_record_matches(self):
        self.assertTrue(certificate_matches(self.root, self.receipt, self.modules))

    def test_failed_or_incomplete_proof_cannot_match(self):
        for key, value in (("status", "pending"), ("compilerExitCode", 1),
                           ("mainTheoremProved", False), ("mainSupremumProved", False),
                           ("sourceClosureFreshlyBuilt", False), ("auditedClosedTargets", 1),
                           ("mathlibTrackedTreeClean", False), ("modulesVerified", 2)):
            with self.subTest(key=key):
                receipt = copy.deepcopy(self.receipt)
                receipt[key] = value
                self.assertFalse(certificate_matches(self.root, receipt, self.modules))

    def test_source_change_or_wrong_closure_cannot_match(self):
        for key, value in (("sourceSha256", "0" * 64), ("source", "Other.lean"), ("module", "Other")):
            with self.subTest(key=key):
                receipt = copy.deepcopy(self.receipt)
                receipt["artifacts"][0][key] = value
                self.assertFalse(certificate_matches(self.root, receipt, self.modules))

    def test_missing_checker_hash_cannot_match(self):
        self.receipt["tools"].pop()
        self.assertFalse(certificate_matches(self.root, self.receipt, self.modules))

    def test_changed_checker_cannot_match(self):
        (self.root / "CheckLean.ps1").write_bytes(b"changed")
        self.assertFalse(certificate_matches(self.root, self.receipt, self.modules))

    def test_changed_or_missing_logs_cannot_match(self):
        for key in ("buildLog", "auditLog"):
            with self.subTest(key=key):
                path = self.root / self.receipt[key]
                original = path.read_bytes()
                path.write_bytes(b"changed")
                self.assertFalse(certificate_matches(self.root, self.receipt, self.modules))
                path.write_bytes(original)

    def test_additional_axiom_cannot_match(self):
        self.receipt["permittedAxioms"].append("sorryAx")
        self.assertFalse(certificate_matches(self.root, self.receipt, self.modules))

    def incremental_receipt(self):
        audit = self.root / self.receipt["auditLog"]
        audit.write_text("\n".join(f"'{target}' depends on axioms: [propext]"
                                   for target in sorted(INCREMENTAL_AUDIT_TARGETS)), encoding="utf-8")
        return {**self.receipt, "status": "incrementally-verified", "sourceClosureFreshlyBuilt": False,
                "modulesReused": 1, "warningsAsErrors": True, "warningCount": 0,
                "literalStatementChecksPassed": True,
                "auditLogSha256": hashlib.sha256(audit.read_bytes()).hexdigest()}

    def test_strict_incremental_record_matches_current_source_only(self):
        receipt = self.incremental_receipt()
        self.assertTrue(incremental_certificate_matches(self.root, receipt, self.modules))
        self.assertFalse(certificate_matches(self.root, receipt, self.modules))
        stale = [{**self.modules[0], "sha256": "0" * 64}]
        self.assertFalse(incremental_certificate_matches(self.root, receipt, stale))
        for key, invalid in (("warningsAsErrors", False), ("warningCount", 1),
                             ("literalStatementChecksPassed", False), ("modulesReused", 0)):
            with self.subTest(key=key):
                self.assertFalse(incremental_certificate_matches(self.root, {**receipt, key: invalid}, self.modules))

    def test_incremental_audit_rejects_extra_axiom_even_with_matching_hash(self):
        receipt = self.incremental_receipt()
        audit = self.root / receipt["auditLog"]
        audit.write_text(audit.read_text(encoding="utf-8").replace("[propext]", "[sorryAx]", 1), encoding="utf-8")
        receipt["auditLogSha256"] = hashlib.sha256(audit.read_bytes()).hexdigest()
        self.assertFalse(incremental_certificate_matches(self.root, receipt, self.modules))


class VerificationDownloadTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        root = Path(self.directory.name)
        self.project, self.output = root / "project", root / "dist"
        self.receipt_path = self.project / "verification" / "main-completion-verified.json"
        self.log_path = self.project / "verification" / "build.log"
        self.receipt_path.parent.mkdir(parents=True)
        self.receipt_path.write_bytes(b'{"status": "verified"}\n')
        self.log_path.write_bytes(b"Compiler check completed.\nEXIT_CODE=0\n")
        self.receipt = {"buildLog": "verification/build.log"}
        self.downloads = self.output / "downloads"
        self.downloads.mkdir(parents=True)
        self.unrelated = {
            "paper.pdf": b"original PDF bytes",
            "unrelated.txt": b"keep this download",
            "verification.json.bak": b"not a generated certificate",
            "verification-build.log.old": b"not the generated build log",
            "assets/keep.bin": b"nested unrelated file",
        }
        for relative, content in self.unrelated.items():
            destination = self.downloads / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(content)

    def assert_unrelated_preserved(self):
        actual = {path.relative_to(self.downloads).as_posix(): path.read_bytes()
                  for path in self.downloads.rglob("*") if path.is_file()}
        self.assertEqual(actual, self.unrelated)
        self.assertEqual(self.receipt_path.read_bytes(), b'{"status": "verified"}\n')
        self.assertEqual(self.log_path.read_bytes(), b"Compiler check completed.\nEXIT_CODE=0\n")

    def test_verified_to_pending_removes_only_stale_generated_downloads(self):
        publish_verification_downloads(self.project, self.output, self.receipt_path,
                                       self.receipt, fresh=True)
        self.assertEqual((self.downloads / "verification.json").read_bytes(),
                         self.receipt_path.read_bytes())
        self.assertEqual((self.downloads / "verification-build.log").read_bytes(),
                         self.log_path.read_bytes())
        publish_verification_downloads(self.project, self.output, self.receipt_path,
                                       self.receipt, fresh=False)
        self.assertFalse((self.downloads / "verification.json").exists())
        self.assertFalse((self.downloads / "verification-build.log").exists())
        self.assert_unrelated_preserved()

    def test_pending_without_downloads_is_idempotent(self):
        for _ in range(2):
            publish_verification_downloads(self.project, self.output, self.receipt_path,
                                           self.receipt, fresh=False)
        self.assert_unrelated_preserved()


if __name__ == "__main__":
    unittest.main(verbosity=2)

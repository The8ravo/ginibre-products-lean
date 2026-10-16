"""Independent scheduler regression tests; no PowerShell or Lean is launched.

The only process launcher used by BuildLean.run is replaced by FakeCompiler.
Every project, object, checkpoint and diagnostic in this suite is temporary.
"""
from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import threading
import time
import traceback
import unittest
from unittest.mock import patch


SCHEDULER_PATH = Path(__file__).with_name("BuildLean.py")
SPEC = importlib.util.spec_from_file_location("scheduler_under_test", SCHEDULER_PATH)
assert SPEC is not None and SPEC.loader is not None
SCHEDULER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SCHEDULER)

DIAMOND = {
    "GinibreProducts.A": [],
    "GinibreProducts.B": ["GinibreProducts.A"],
    "GinibreProducts.C": ["GinibreProducts.A"],
    "GinibreProducts.D": ["GinibreProducts.B", "GinibreProducts.C"],
    "Audit": ["GinibreProducts.D"],
}


def source_path(project: Path, name: str) -> Path:
    return project / (name.replace(".", "/") + ".lean")


def object_path(project: Path, name: str) -> Path:
    return project / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")


def make_project(project: Path, modules: dict[str, list[str]]) -> Path:
    for name, imports in modules.items():
        path = source_path(project, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(f"import {dep}\n" for dep in imports) +
                        f"-- temporary fake module {name}\n", encoding="utf-8")
    for relative in SCHEDULER.BUILD_INPUTS:
        path = project / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"temporary input {relative}\n", encoding="utf-8")
    shell = project / "fake-pwsh-never-executed.bin"
    shell.write_bytes(b"This file is hashed only. Popen is always mocked.\n")
    return shell


class FakeCompiler:
    """Popen replacement with dependency checks and deterministic fake objects."""

    def __init__(self, project, modules, *, delays=None, failures=(), warnings=(),
                 no_output=(), changed_sources=(), changed_objects=(), raises=()):
        self.project = project
        self.modules = modules
        self.delays = delays or {}
        self.failures = set(failures)
        self.warnings = set(warnings)
        self.no_output = set(no_output)
        self.changed_sources = set(changed_sources)
        self.changed_objects = set(changed_objects)
        self.raises = set(raises)
        self.lock = threading.Lock()
        self.started = []
        self.finished = []
        self.active = set()
        self.peak = 0
        self.violations = []

    def __call__(self, args, *, cwd, stdout, stderr, **unused):
        assert Path(cwd) == self.project
        relative = args[args.index("-Source") + 1]
        name = Path(relative).with_suffix("").as_posix().replace("/", ".")
        output = self.project / args[args.index("-Output") + 1]
        with self.lock:
            for dep in self.modules[name]:
                if not object_path(self.project, dep).is_file():
                    self.violations.append((name, "missing dependency object", dep))
                if dep in self.active:
                    self.violations.append((name, "dependency still running", dep))
            self.started.append(name)
            self.active.add(name)
            self.peak = max(self.peak, len(self.active))

        compiler = self

        class FakeProcess:
            def wait(self):
                try:
                    time.sleep(compiler.delays.get(name, 0.012))
                    if name in compiler.raises:
                        raise OSError(f"deliberate fake launch/wait error at {name}")
                    message = (f"Checking Lean source: {relative}\n"
                               f"mock Unicode proof diagnostic: ∀ n, ℝ → ℕ; α ≤ β\n")
                    if name in compiler.warnings:
                        message += f"{relative}:1:0: warning: deliberate mock warning\n"
                    if name in compiler.failures:
                        message += f"{relative}:1:0: error: deliberate mock failure α\n"
                    stdout.write(message.encode("utf-8"))
                    stdout.flush()
                    if name not in compiler.failures and name not in compiler.no_output:
                        payload = source_path(compiler.project, name).read_bytes()
                        payload += (compiler.project / "CheckLean.ps1").read_bytes()
                        payload += b"".join(object_path(compiler.project, dep).read_bytes()
                                            for dep in compiler.modules[name])
                        output.parent.mkdir(parents=True, exist_ok=True)
                        output.write_bytes(hashlib.sha256(payload).digest())
                    if name in compiler.changed_sources:
                        with source_path(compiler.project, name).open("a", encoding="utf-8") as stream:
                            stream.write("-- changed while compiling\n")
                    if name in compiler.changed_objects:
                        for dep in compiler.modules[name]:
                            object_path(compiler.project, dep).write_bytes(b"external object mutation")
                    return 1 if name in compiler.failures else 0
                finally:
                    with compiler.lock:
                        compiler.active.remove(name)
                        compiler.finished.append(name)

        return FakeProcess()


def run_fake(project, shell, compiler, *, jobs=4, resume=False,
             allow_warnings=False, memory=None):
    captured = io.StringIO()
    error = None
    code = None
    memory_fn = memory if memory is not None else lambda: 100 * SCHEDULER.GIB
    with patch.object(SCHEDULER.subprocess, "Popen", compiler), \
         patch.object(SCHEDULER, "available_memory", memory_fn), \
         contextlib.redirect_stdout(captured), contextlib.redirect_stderr(captured):
        try:
            code = SCHEDULER.run(project, str(shell), jobs, resume, allow_warnings)
        except Exception as exc:
            error = exc
            captured.write(traceback.format_exc())
    checkpoint_path = project / "verification/parallel-checkpoint.json"
    checkpoint = json.loads(checkpoint_path.read_text()) if checkpoint_path.exists() else {}
    return code, error, captured.getvalue(), checkpoint


class SchedulerTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(
            prefix="ginibre-fake-scheduler-", dir=SCHEDULER_PATH.parent)
        self.addCleanup(self.temporary.cleanup)
        self.project = Path(self.temporary.name)
        self.shell = make_project(self.project, DIAMOND)

    def build(self, modules=DIAMOND, **kwargs):
        run_keys = {key: kwargs.pop(key) for key in
                    ("jobs", "resume", "allow_warnings", "memory") if key in kwargs}
        compiler = FakeCompiler(self.project, modules, **kwargs)
        result = run_fake(self.project, self.shell, compiler, **run_keys)
        return compiler, result

    def assert_success(self, result):
        code, error, output, checkpoint = result
        self.assertIsNone(error, output + "\n" + repr(error))
        self.assertEqual(code, 0, output)
        self.assertTrue(checkpoint["complete"])
        return checkpoint

    def assert_rejected(self, result):
        code, error, output, checkpoint = result
        self.assertTrue(error is not None or code != 0, output)
        self.assertFalse(checkpoint.get("complete", False))

    def test_checkpoint_replace_retries_transient_permission_locks(self):
        target = self.project / "checkpoint.json"
        temporary = self.project / "checkpoint.tmp"
        target.write_text("old", encoding="utf-8")
        temporary.write_text("new", encoding="utf-8")
        real_replace = SCHEDULER.os.replace
        attempts = []

        def replace(source, destination):
            attempts.append((source, destination))
            if len(attempts) <= 2:
                raise PermissionError("deliberate transient Windows sharing lock")
            return real_replace(source, destination)

        with patch.object(SCHEDULER.os, "replace", side_effect=replace), \
             patch.object(SCHEDULER.time, "sleep") as sleep:
            SCHEDULER.atomic_replace_checkpoint(temporary, target)
        self.assertEqual(len(attempts), 3)
        self.assertEqual(sleep.call_args_list, [unittest.mock.call(.1), unittest.mock.call(.1)])
        self.assertEqual(target.read_text(), "new")
        self.assertFalse(temporary.exists())

    def test_checkpoint_replace_persistent_lock_preserves_old_checkpoint(self):
        target = self.project / "checkpoint.json"
        temporary = self.project / "checkpoint.tmp"
        target.write_text("old", encoding="utf-8")
        temporary.write_text("new", encoding="utf-8")
        with patch.object(SCHEDULER.os, "replace", side_effect=PermissionError("persistent lock")) as replace, \
             patch.object(SCHEDULER.time, "sleep") as sleep:
            with self.assertRaisesRegex(PermissionError, "persistent lock"):
                SCHEDULER.atomic_replace_checkpoint(temporary, target)
        self.assertEqual(replace.call_count, 50)
        self.assertEqual(sleep.call_count, 49)
        self.assertTrue(all(item == unittest.mock.call(.1) for item in sleep.call_args_list))
        self.assertEqual(target.read_text(), "old")
        self.assertEqual(temporary.read_text(), "new")

    def test_checkpoint_replace_unrelated_oserror_propagates_immediately(self):
        target = self.project / "checkpoint.json"
        temporary = self.project / "checkpoint.tmp"
        target.write_text("old", encoding="utf-8")
        temporary.write_text("new", encoding="utf-8")
        with patch.object(SCHEDULER.os, "replace", side_effect=OSError("unrelated failure")) as replace, \
             patch.object(SCHEDULER.time, "sleep") as sleep:
            with self.assertRaisesRegex(OSError, "unrelated failure"):
                SCHEDULER.atomic_replace_checkpoint(temporary, target)
        self.assertEqual(replace.call_count, 1)
        sleep.assert_not_called()
        self.assertEqual(target.read_text(), "old")
        self.assertEqual(temporary.read_text(), "new")

    def test_diamond_dependencies_overlap_and_fresh_receipt(self):
        compiler, result = self.build(delays={"GinibreProducts.B": .09,
                                             "GinibreProducts.C": .09})
        checkpoint = self.assert_success(result)
        self.assertEqual(compiler.violations, [])
        self.assertEqual(compiler.peak, 2)
        self.assertEqual(set(compiler.finished), set(DIAMOND))
        self.assertEqual(checkpoint["reused"], 0)
        self.assertEqual(checkpoint["completed"], len(DIAMOND))
        self.assertEqual(checkpoint["warningCount"], 0)
        self.assertTrue(all(item["warningFree"] for item in checkpoint["accepted"]))
        self.assertEqual({item["module"] for item in checkpoint["accepted"]}, set(DIAMOND))
        self.assertIn("∀ n, ℝ → ℕ; α ≤ β", result[2])

    def test_four_worker_limit_with_wide_ready_frontier(self):
        wide = {f"GinibreProducts.Leaf{i}": [] for i in range(8)}
        wide["Audit"] = list(wide)
        self.shell = make_project(self.project, wide)
        compiler, result = self.build(wide, delays={name: .06 for name in wide}, jobs=4)
        self.assert_success(result)
        self.assertEqual(compiler.peak, 4)
        self.assertEqual(compiler.violations, [])

    def test_eight_worker_limit_with_wide_ready_frontier(self):
        wide = {f"GinibreProducts.Leaf{i}": [] for i in range(12)}
        wide["Audit"] = list(wide)
        self.shell = make_project(self.project, wide)
        compiler, result = self.build(wide, delays={name: .06 for name in wide}, jobs=8)
        self.assert_success(result)
        self.assertEqual(compiler.peak, 8)
        self.assertEqual(compiler.violations, [])

    def test_twelve_worker_limit_with_wide_ready_frontier(self):
        wide = {f"GinibreProducts.Leaf{i}": [] for i in range(16)}
        wide["Audit"] = list(wide)
        self.shell = make_project(self.project, wide)
        compiler, result = self.build(wide, delays={name: .06 for name in wide}, jobs=12)
        self.assert_success(result)
        self.assertEqual(compiler.peak, 12)
        self.assertEqual(compiler.violations, [])

    def test_worker_failure_stops_descendants_and_drains_other_workers(self):
        modules = {"GinibreProducts.Fail": [], "GinibreProducts.Slow": [],
                   "GinibreProducts.Join": ["GinibreProducts.Fail", "GinibreProducts.Slow"],
                   "Audit": ["GinibreProducts.Join"]}
        self.shell = make_project(self.project, modules)
        compiler, result = self.build(modules, failures={"GinibreProducts.Fail"},
                                      delays={"GinibreProducts.Fail": .01,
                                              "GinibreProducts.Slow": .1})
        self.assert_rejected(result)
        self.assertEqual(set(compiler.started), {"GinibreProducts.Fail", "GinibreProducts.Slow"})
        self.assertEqual(set(compiler.finished), set(compiler.started))
        self.assertFalse(compiler.active)
        self.assertIn("deliberate mock failure α", result[2])
        self.assertNotIn("GinibreProducts.Fail", {r["module"] for r in result[3]["accepted"]})

    def test_worker_exception_drains_other_workers(self):
        modules = {"GinibreProducts.Fail": [], "GinibreProducts.Slow": [],
                   "Audit": ["GinibreProducts.Fail", "GinibreProducts.Slow"]}
        self.shell = make_project(self.project, modules)
        compiler, result = self.build(modules, raises={"GinibreProducts.Fail"},
                                      delays={"GinibreProducts.Fail": .01,
                                              "GinibreProducts.Slow": .1})
        self.assert_rejected(result)
        self.assertFalse(compiler.active)
        self.assertEqual(set(compiler.finished), set(compiler.started))
        self.assertNotIn("Audit", compiler.started)

    def test_unchanged_resume_reuses_all_verified_objects(self):
        self.assert_success(self.build()[1])
        compiler, result = self.build(resume=True)
        checkpoint = self.assert_success(result)
        self.assertEqual(compiler.started, [])
        self.assertEqual(checkpoint["reused"], len(DIAMOND))

    def test_changed_source_invalidates_only_dependent_branch(self):
        self.assert_success(self.build()[1])
        with source_path(self.project, "GinibreProducts.B").open("a", encoding="utf-8") as stream:
            stream.write("-- new source\n")
        compiler, result = self.build(resume=True)
        checkpoint = self.assert_success(result)
        self.assertEqual(set(compiler.started), {"GinibreProducts.B", "GinibreProducts.D", "Audit"})
        self.assertEqual(checkpoint["reused"], 2)

    def test_changed_object_is_not_reused(self):
        self.assert_success(self.build()[1])
        object_path(self.project, "GinibreProducts.B").write_bytes(b"corrupt prior object")
        compiler, result = self.build(resume=True)
        self.assert_success(result)
        self.assertIn("GinibreProducts.B", compiler.started)
        self.assertEqual(compiler.violations, [])

    def test_tool_change_invalidates_whole_cache(self):
        self.assert_success(self.build()[1])
        with (self.project / "CheckLean.ps1").open("a", encoding="utf-8") as stream:
            stream.write("# changed compiler wrapper\n")
        compiler, result = self.build(resume=True)
        checkpoint = self.assert_success(result)
        self.assertEqual(set(compiler.started), set(DIAMOND))
        self.assertEqual(checkpoint["reused"], 0)

    def test_shell_binary_change_invalidates_whole_cache(self):
        self.assert_success(self.build()[1])
        self.shell.write_bytes(b"changed fake PowerShell binary")
        compiler, result = self.build(resume=True)
        checkpoint = self.assert_success(result)
        self.assertEqual(set(compiler.started), set(DIAMOND))
        self.assertEqual(checkpoint["reused"], 0)

    def test_strict_policy_cannot_reuse_warningful_cache(self):
        allowed = self.assert_success(self.build(warnings={"GinibreProducts.A"}, allow_warnings=True)[1])
        self.assertFalse(allowed["warningsAsErrors"])
        self.assertEqual(allowed["warningModules"], ["GinibreProducts.A"])
        compiler, result = self.build(resume=True, allow_warnings=True)
        allowed = self.assert_success(result)
        self.assertEqual(compiler.started, [])
        self.assertEqual(allowed["warningModules"], ["GinibreProducts.A"])
        compiler, result = self.build(resume=True, warnings={"GinibreProducts.A"})
        self.assert_rejected(result)
        self.assertEqual(set(compiler.started), set(DIAMOND))
        self.assertEqual(result[3]["reused"], 0)
        self.assertIn("deliberate mock warning", result[2])

    def test_upstream_warning_allows_descendants_but_strict_run_fails(self):
        compiler, result = self.build(warnings={"GinibreProducts.A"})
        self.assert_rejected(result)
        self.assertIsNone(result[1])
        self.assertEqual(set(compiler.started), set(DIAMOND))
        self.assertEqual(compiler.violations, [])
        checkpoint = result[3]
        self.assertTrue(checkpoint["warningsAsErrors"])
        self.assertEqual(checkpoint["completed"], len(DIAMOND))
        self.assertEqual(checkpoint["warningCount"], 1)
        self.assertEqual(checkpoint["warningModules"], ["GinibreProducts.A"])
        flags = {entry["module"]: entry["warningFree"] for entry in checkpoint["accepted"]}
        self.assertFalse(flags["GinibreProducts.A"])
        self.assertTrue(all(flag for name, flag in flags.items() if name != "GinibreProducts.A"))

    def test_independent_warnings_are_collected_in_one_pass(self):
        warnings = {"GinibreProducts.B", "GinibreProducts.C"}
        compiler, result = self.build(warnings=warnings,
                                      delays={name: .05 for name in warnings})
        self.assert_rejected(result)
        self.assertIsNone(result[1])
        self.assertEqual(set(compiler.started), set(DIAMOND))
        self.assertEqual(result[3]["warningCount"], 2)
        self.assertEqual(result[3]["warningModules"], sorted(warnings))
        self.assertEqual(compiler.peak, 2)
        self.assertEqual(compiler.violations, [])
        self.assertIn("Compiled all 5 local modules", result[2])

    def test_strict_resume_recompiles_cached_warning_module(self):
        self.assert_rejected(self.build(warnings={"GinibreProducts.B"})[1])
        compiler, result = self.build(resume=True, warnings={"GinibreProducts.B"})
        self.assert_rejected(result)
        self.assertIsNone(result[1])
        self.assertEqual(compiler.started, ["GinibreProducts.B"])
        self.assertEqual(result[3]["reused"], len(DIAMOND) - 1)
        self.assertEqual(result[3]["warningModules"], ["GinibreProducts.B"])

    def test_fixing_warning_rebuilds_dependents_and_reuses_unaffected_branch(self):
        self.assert_rejected(self.build(warnings={"GinibreProducts.B"})[1])
        with source_path(self.project, "GinibreProducts.B").open("a", encoding="utf-8") as stream:
            stream.write("-- warning fixed\n")
        compiler, result = self.build(resume=True)
        checkpoint = self.assert_success(result)
        self.assertEqual(set(compiler.started), {"GinibreProducts.B", "GinibreProducts.D", "Audit"})
        self.assertEqual(checkpoint["reused"], 2)
        self.assertEqual(checkpoint["warningCount"], 0)
        self.assertEqual(checkpoint["warningModules"], [])
        self.assertTrue(all(entry["warningFree"] is True for entry in checkpoint["accepted"]))

    def test_strict_resume_requires_explicit_warning_free_cache_flag(self):
        self.assert_success(self.build()[1])
        checkpoint_path = self.project / "verification/parallel-checkpoint.json"
        checkpoint = json.loads(checkpoint_path.read_text())
        for entry in checkpoint["accepted"]:
            if entry["module"] == "GinibreProducts.B":
                del entry["warningFree"]
        checkpoint_path.write_text(json.dumps(checkpoint), encoding="utf-8")
        compiler, result = self.build(resume=True)
        self.assert_success(result)
        self.assertEqual(compiler.started, ["GinibreProducts.B"])

    def test_fresh_run_never_accepts_unchanged_stale_objects(self):
        for name in DIAMOND:
            path = object_path(self.project, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"preexisting object")
        compiler, result = self.build(no_output=set(DIAMOND))
        self.assert_rejected(result)
        self.assertEqual(compiler.started, ["GinibreProducts.A"])
        self.assertIn("fresh object", result[2])

    def test_fresh_run_rejects_missing_output_even_after_exit_zero(self):
        compiler, result = self.build(no_output={"GinibreProducts.A"})
        self.assert_rejected(result)
        self.assertEqual(compiler.started, ["GinibreProducts.A"])

    def test_source_change_during_compile_stops_descendants(self):
        compiler, result = self.build(changed_sources={"GinibreProducts.A"})
        self.assert_rejected(result)
        self.assertEqual(compiler.started, ["GinibreProducts.A"])
        self.assertIn("Source changed", str(result[1]))
        self.assertFalse(compiler.active)

    def test_external_dependency_object_change_is_caught_before_complete(self):
        compiler, result = self.build(changed_objects={"GinibreProducts.B"})
        self.assert_rejected(result)
        self.assertIn("completed source or object changed", str(result[1]))
        self.assertFalse(compiler.active)

    def test_warming_worker_memory_reservation_limits_admission(self):
        modules = {"GinibreProducts.A": [], "GinibreProducts.B": [],
                   "Audit": ["GinibreProducts.A", "GinibreProducts.B"]}
        self.shell = make_project(self.project, modules)
        compiler, result = self.build(modules, delays={name: .04 for name in modules},
                                      memory=lambda: 6 * SCHEDULER.GIB)
        self.assert_success(result)
        self.assertEqual(compiler.peak, 1)

    def test_nine_gib_admits_four_warming_workers(self):
        wide = {f"GinibreProducts.Leaf{i}": [] for i in range(8)}
        wide["Audit"] = list(wide)
        self.shell = make_project(self.project, wide)
        compiler, result = self.build(wide, delays={name: .06 for name in wide}, jobs=8,
                                      memory=lambda: 9 * SCHEDULER.GIB)
        self.assert_success(result)
        self.assertEqual(compiler.peak, 4)
        self.assertEqual(compiler.violations, [])

    def test_cycle_and_missing_local_source_fail_before_dispatch(self):
        source_path(self.project, "GinibreProducts.A").write_text(
            "import GinibreProducts.D\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Import cycle"):
            SCHEDULER.graph(self.project)
        source_path(self.project, "GinibreProducts.A").write_text(
            "import GinibreProducts.Absent\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Missing local source"):
            SCHEDULER.graph(self.project)


if __name__ == "__main__":
    unittest.main(verbosity=2)

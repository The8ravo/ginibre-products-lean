"""Publish the prior certificate only if its two theorem dependency closures match."""
import argparse
import json
from pathlib import Path
import shutil

from build_proof_data import certificate_matches


def publish(project, output):
    receipt_path = project / "verification/main-completion-verified.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8-sig"))
    old_modules = [
        {"name": artifact["module"], "path": artifact["source"],
         "sha256": artifact["sourceSha256"].lower()}
        for artifact in receipt["artifacts"]
    ]
    if not certificate_matches(project, receipt, old_modules):
        raise ValueError("The historical certificate or its supporting logs did not match")

    proof = json.loads((output / "proof-data.json").read_text(encoding="utf-8"))
    current = {module["name"]: module for module in proof["modules"]}
    old = {module["name"]: module for module in old_modules}
    closure = set()

    def visit(name):
        if name in closure:
            return
        module = current[name]
        previous = old[name]
        if module["path"] != previous["path"] or module["sha256"] != previous["sha256"]:
            raise ValueError(f"Historical theorem dependency changed: {name}")
        closure.add(name)
        for dependency in module["imports"]:
            visit(dependency)

    visit("GinibreProducts.Main.Theorem")
    main_modules = len(closure)
    # The root import list can grow. Check the original audit file itself.
    old_audit = old["Audit.MainCompletion"]
    if current["Audit.MainCompletion"]["sha256"] != old_audit["sha256"]:
        raise ValueError("Historical main audit changed")

    downloads = output / "downloads"
    shutil.copyfile(receipt_path, downloads / "previous-verification.json")
    shutil.copyfile(project / receipt["buildLog"], downloads / "previous-verification-build.log")
    record = {
        key: receipt[key]
        for key in ("checkedUtc", "compilerExitCode", "modulesVerified", "auditedClosedTargets",
                    "permittedAxioms", "mathlibRevision", "mathlibTrackedTreeClean")
    }
    record.update(
        status="previously-verified", sourceClosureFreshlyBuilt=False,
        mainProofSourceClosureUnchanged=True, mainProofModules=main_modules,
        currentSourceModules=len(current), fullRerunCompleted=False,
        priorCertificateUrl="downloads/previous-verification.json",
        priorBuildLogUrl="downloads/previous-verification-build.log",
    )
    (output / "verification.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return {"status": record["status"], "mainProofModules": main_modules}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(publish(args.project.resolve(), args.output.resolve())))

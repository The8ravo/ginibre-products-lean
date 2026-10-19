"""Publish a clearly labelled prior record after a source-only cleanup.

This script performs static comparisons only. It never compiles Lean and never
labels the current closure as freshly built.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

from build_proof_data import certificate_matches


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def publish(project, output, continuity_path):
    report = json.loads(continuity_path.read_text(encoding='utf-8'))
    proof = json.loads((output / 'proof-data.json').read_text(encoding='utf-8'))
    certificate_path = project / 'verification/main-completion-verified.json'
    certificate = json.loads(certificate_path.read_text(encoding='utf-8-sig'))
    if certificate_matches(project, certificate, proof['modules']):
        return {'status': 'current-fresh-record-already-available'}
    if not (report['status'] == 'passed' and report['mainProofSourceClosureUnchanged'] is True
            and report['allRetainedMathematicalSourcesUnchanged'] is True
            and report['currentSourceClosureFreshlyBuilt'] is False
            and report['fullRerunCompleted'] is False
            and report['repeatRunCancelled'] is True
            and report['noLeanCommandsAfterCancellation'] is True):
        raise ValueError('A valid static source-continuity record is required')
    if sha(certificate_path) != report['previousCertificateSha256']:
        raise ValueError('The prior certificate changed')
    if not (certificate['status'] == 'verified'
            and certificate['mainTheoremProved'] is True and certificate['mainSupremumProved'] is True
            and certificate['modulesVerified'] == report['previousModulesVerified']
            and certificate['checkedUtc'] == report['previousCheckedUtc']):
        raise ValueError('The prior certificate does not match its continuity record')
    old = {item['module']: item for item in certificate['artifacts']}
    rows = {item['module']: item for item in report['sourceRows']}
    modules = {item['name']: item for item in proof['modules']}
    if len(modules) != report['currentModules'] or set(rows) != set(modules):
        raise ValueError('The current source index changed')
    permitted_edits = {item['module']: item for item in report['changedAuditModules']}
    for name, module in modules.items():
        row = rows[name]
        path = project / module['path']
        digest = sha(path)
        if digest != module['sha256'] or digest != row['sourceSha256']:
            raise ValueError('A current source changed: ' + name)
        if module['path'] != row['source'] or row['previousSourceSha256'] != old[name]['sourceSha256'].lower():
            raise ValueError('Invalid previous source binding: ' + name)
        if row['unchanged']:
            if digest != old[name]['sourceSha256'].lower():
                raise ValueError('A retained proof source changed: ' + name)
        elif name not in permitted_edits or not name.startswith('Audit.') or digest != permitted_edits[name]['newSha256']:
            raise ValueError('Only the reviewed audit-line deletions are permitted')
    removed = {item['module'] for item in report['removedModules']}
    if set(old) - set(modules) != removed:
        raise ValueError('The removed module set changed')
    for item in report['removedModules']:
        if (project / item['relativePath']).exists():
            raise ValueError('An obsolete module remains')
    main = set()
    def visit(name):
        if name in main:
            return
        main.add(name)
        for dep in modules[name]['imports']:
            visit(dep)
    visit('GinibreProducts.Main.Theorem')
    if len(main) != report['mainProofModules'] or main != set(report['mainProofModuleNames']):
        raise ValueError('The main proof dependency closure changed')
    if not all(rows[name]['unchanged'] for name in main):
        raise ValueError('The main proof is not unchanged')
    for item in certificate['tools']:
        if sha(project / item['path']).upper() != item['sha256']:
            raise ValueError('A verification tool changed')
    log_path = project / certificate['buildLog']
    if sha(log_path).upper() != certificate['buildLogSha256']:
        raise ValueError('The prior build log changed')
    downloads = output / 'downloads'
    downloads.mkdir(exist_ok=True)
    shutil.copyfile(certificate_path, downloads / 'previous-verification.json')
    shutil.copyfile(log_path, downloads / 'previous-verification-build.log')
    record = {key: certificate[key] for key in ('checkedUtc', 'compilerExitCode', 'modulesVerified',
        'auditedClosedTargets', 'permittedAxioms', 'mathlibRevision', 'mathlibTrackedTreeClean')}
    record.update(status='previously-verified', sourceClosureFreshlyBuilt=False,
        mainProofSourceClosureUnchanged=True, mainProofModules=len(main),
        currentSourceModules=len(modules), previousSourceCommit=report['previousSourceCommit'],
        priorCertificateUrl='downloads/previous-verification.json',
        priorBuildLogUrl='downloads/previous-verification-build.log',
        certificateUrl='downloads/previous-verification.json',
        buildLogUrl='downloads/previous-verification-build.log',
        verificationPolicy=report['verificationPolicy'], fullRerunCompleted=False,
        repeatRunCancelled=True)
    (output / 'verification.json').write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
    return {'status': record['status'], 'currentModules': len(modules), 'mainProofModules': len(main)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', required=True, type=Path)
    parser.add_argument('--output', type=Path, default=Path(__file__).resolve().parents[1] / 'dist')
    parser.add_argument('--continuity', type=Path, default=Path(__file__).resolve().parents[1] / 'qa/author-source-continuity.json')
    args = parser.parse_args()
    print(json.dumps(publish(args.project.resolve(), args.output.resolve(), args.continuity.resolve())))

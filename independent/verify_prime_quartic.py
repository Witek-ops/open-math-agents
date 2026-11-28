"""Recheck the complete quartic-primality classification with an installed Mathlib."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', default=shutil.which('lean'))
parser.add_argument('--packages', type=Path, help='Existing Lake .lake/packages directory')
parser.add_argument('--git', default=shutil.which('git'))
args = parser.parse_args()
if not args.lean:
    parser.error('Pass --lean with the Lean 4.33.1 executable path')
source = Path(__file__).with_name('PrimeQuarticClassification.lean')
text = source.read_text(encoding='utf-8')
if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern)\b', text):
    raise SystemExit('Forbidden proof escape in source')
env = dict(os.environ)
env['LEAN_NUM_THREADS'] = '1'
cwd = Path.cwd()
expected_revision = '0df444a360eaa60ab8c11dca51a86af692955474'
actual_revision = None
if args.packages:
    packages = args.packages.resolve()
    libraries = [p / '.lake/build/lib/lean' for p in packages.iterdir()
                 if p.is_dir() and (p / '.lake/build/lib/lean').is_dir()]
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in libraries)
    cwd = packages.parent.parent
    if args.git:
        actual_revision = subprocess.check_output(
            [args.git, '-C', str(packages / 'mathlib'), 'rev-parse', 'HEAD'],
            text=True, encoding='utf-8').strip()
        if actual_revision != expected_revision:
            raise SystemExit('Mathlib revision differs from the verified pin: ' + actual_revision)
version = subprocess.check_output([args.lean, '--version'], text=True, encoding='utf-8')
if 'version 4.33.1,' not in version:
    raise SystemExit('Use Lean 4.33.1; found: ' + version)
names = ['factorization', 'not_prime_fourth', 'classification', 'solution_set', 'one_variable']
queries = ''.join('#print axioms PrimeQuarticClassification.' + n + '\n' for n in names)
stages = {}
logs = {}
for label, program in [('source_check', text), ('axioms', text + '\n' + queries)]:
    start = time.monotonic()
    result = subprocess.run([args.lean, '-M4096', '-j1', '--stdin'],
        input=program, cwd=cwd, env=env, capture_output=True, text=True,
        encoding='utf-8', timeout=90,
        creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0))
    stages[label] = dict(returncode=result.returncode,
                         seconds=round(time.monotonic() - start, 3))
    logs[label] = result.stdout + result.stderr
    if result.returncode:
        raise SystemExit(label + ' failed:\n' + logs[label])
reports = {}
for name in names:
    full = 'PrimeQuarticClassification.' + name
    match = re.search("'" + re.escape(full) + r"' depends on axioms: \[(.*?)\]",
                      logs['axioms'], re.S)
    if match:
        axioms = sorted({a.strip() for a in match[1].replace('\n', ' ').split(',') if a.strip()})
    elif "'" + full + "' does not depend on any axioms" in logs['axioms']:
        axioms = []
    else:
        raise SystemExit('Missing axiom report for ' + full)
    if not set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('Unexpected axioms: ' + repr(axioms))
    reports[full] = axioms
print(json.dumps(dict(verdict='passed', source_sha256_utf8_lf=hashlib.sha256(
    text.encode('utf-8')).hexdigest(), lean_version=version.strip(),
    expected_mathlib_revision=expected_revision, actual_mathlib_revision=actual_revision,
    method='Unchanged UTF-8 source through standard input; separate axiom audit',
    stages=stages, axiom_reports=reports), indent=2))

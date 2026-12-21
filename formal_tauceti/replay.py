"""Audit the separate, pinned external cohomological specialization."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / 'audit' / 'cohomology389'
sys.path.insert(0, str(ROOT.parent / 'python'))
from audit_lean import check_axiom_log

def run(args, filename):
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    (OUT / filename).write_text(result.stdout + result.stderr)
    if result.returncode:
        print(result.stdout + result.stderr, flush=True)
        raise RuntimeError(f'{filename} failed')
    return result.stdout + result.stderr

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    pins = {'TauCeti': '9417c6f053b8881b189573ee368b2d9a9610d05a',
            'mathlib': '59eeb892afd065d2c2235b764388c2ea2f47e00b'}
    for name, expected in pins.items():
        actual = subprocess.check_output(
            ['git', '-C', str(ROOT / '.lake' / 'packages' / name), 'rev-parse', 'HEAD'],
            text=True).strip()
        if actual != expected:
            raise RuntimeError(f'unexpected {name} revision: {actual}')
    run(['lake', 'env', 'lean', 'Cohomology389.lean'], 'replay.log')
    run(['lake', 'env', 'lean', 'Local389.lean'], 'local-389-replay.log')
    run(['lake', 'env', 'lean', 'ShaEndgame389.lean'], 'sha-endgame-replay.log')
    names = re.findall(r'^#print axioms (\S+)', (ROOT / 'Audit.lean').read_text(), re.M)
    axioms = run(['lake', 'env', 'lean', 'Audit.lean'], 'axioms.log')
    reports = check_axiom_log(axioms, names, allowed={'propext', 'Classical.choice', 'Quot.sound'})
    sources = ['Cohomology389.lean', 'Local389.lean', 'ShaEndgame389.lean', 'Audit.lean', 'lakefile.toml', 'lake-manifest.json',
               'lean-toolchain', 'replay.py']
    receipt = {'status': 'kernel_replay_passed', 'pins': pins, 'declarations': reports,
               'lean_version': run(['lake', 'env', 'lean', '--version'], 'toolchain.log').strip(),
               'scaled_389a1_cohomological_kummer_comparison_formalized': True,
               'scaled_389a1_norm_kernel_comparison_formalized': True,
               'full_local_389_unramifiedness_formalized': True,
               'all_odd_local_images_unramified_formalized': True,
               'all_selmer_classes_unramified_outside_two_formalized': True,
               'scaled_curve_cohomological_explicit_selmer_equivalence_formalized': True,
               'old_project_squareclass_transport_formalized': False,
               'full_local_valuation_completeness_formalized': False,
               'selmer_upper_bound_formalized': False,
               'actual_cohomological_Sha_conditional_endgame_formalized': True,
               'Sha_vanishing_formalized': False,
               'source_sha256': {n: hashlib.sha256((ROOT / n).read_bytes()).hexdigest()
                                 for n in sources}}
    (OUT / 'receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(f'PASS: {len(names)} specialized declarations; standard axiom allowlist passed')

if __name__ == '__main__':
    main()

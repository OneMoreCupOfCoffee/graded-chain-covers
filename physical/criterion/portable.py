"""Recheck the proof and a negative control with a trusted Nanoda executable.

python -I -B portable.py PATH_TO_NANODA [DIRECTORY_WITH_PROOF]
Requires Python 3.11+ and no Lean installation.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
DEFS = ['Review.classification', 'Review.RatioOne', 'LocalFlags.Tests', 'LocalFlags.Pass',
        'IntervalLaw.Flow', 'Flux.edge', 'Tasks.taskRank', 'Tasks.Chains', 'DownSet',
        'Tickets.Deck.Space.peak', 'Tickets.Deck.Space.total', 'History.minimum',
        'History.largest', 'History.layer', 'FlagWords.StrictCover', 'FlagWords.StrictFlag',
        'FlagWords.Chain']
THEOREMS = ['Review.classified']
SUCCESS = r'Checked [1-9][0-9]* declarations with no errors'


def config():
    return dict(export_file_path='proof.ndjson', use_stdin=False, num_threads=4,
                stack_size_bytes=67108864, permitted_axioms=AXIOMS,
                unpermitted_axiom_hard_error=True, nat_extension=True,
                string_extension=True, pp_declars=DEFS + THEOREMS,
                pp_to_stdout=False, pp_output_path='readback.txt',
                pp_options=dict(proofs=False, width=115), print_success_message=True)


def guard(ok, label):
    if not ok:
        raise ValueError(label)


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def readback(p):
    text = p.read_text(encoding='utf8').strip()
    for kind, names in [('def', DEFS), ('theorem', THEOREMS)]:
        for name in names:
            pattern = rf'^{kind}\s+{re.escape(name)}(?=[\s:.(])'
            guard(len(re.findall(pattern, text, re.M)) == 1, 'missing or repeated ' + name)
    guard(re.search(r'^theorem Review\.classified\s*:\s*Review\.classification\s*:=\s*_\s*$',
                    text, re.M), 'unexpected type of Review.classified')
    # Inspect the target itself. Conditional lemmas in the proof are legitimate.
    # No premise of the final equivalences may be a missing estimate.
    def body(name):
        match = re.search(rf'^def\s+{re.escape(name)}(?=[\s:.(]).*?(?=^(?:def|theorem|axiom)\s|\Z)',
                          text, re.M | re.S)
        guard(match, 'missing body ' + name)
        return ' '.join(match[0].split())

    claim, ratio = body('Review.classification'), body('Review.RatioOne')
    guard(claim.count('Iff ') == 2 and claim.count('Review.RatioOne') == 2 and
          claim.count('OfNat.ofNat 2') == 2 and
          all(k in claim for k in ('And ', 'LocalFlags.Tests', 'Tasks.Chains', 'Tasks.taskRank',
                                    'Fintype', 'BoundedOrder', 'Nontrivial', 'Nonempty', 'CovBy')),
          'expected both quantified equivalences')
    guard(all(k in ratio for k in ('Real', 'LT.lt', 'Exists', 'Fintype.card', 'Tickets.Deck.Space.peak',
                                    'History.minimum', 'LE.le', 'OfNat.ofNat 1')),
          'expected rank profile bounds on the actual minimum')
    guard(all(k not in claim + ratio for k in ('Review.estimates', 'Review.Numeric',
          'Review.sufficient', 'Review.results', 'deterministic', 'ScalarBound', 'SoundAt',
          'Tickets.Deck.Space.qualifies', 'Tickets.Deck.Space.Prepared')),
          'unexpected conditional premise')
    guard('FlagWords.StrictCover' in body('History.minimum')
          and 'History.layer' in body('History.largest')
          and 'StrictMono' in body('History.layer')
          and 'FlagWords.StrictFlag' in body('FlagWords.StrictCover')
          and 'Equivalence' in body('Tasks.Chains')
          and 'LocalFlags.Pass' in body('LocalFlags.Tests')
          and 'IntervalLaw.Flow' in body('LocalFlags.Pass')
          and 'Flux.edge' in body('IntervalLaw.Flow'), 'unexpected underlying definitions')
    return text


def invalidate(path):
    """Replace the proof of Review.classified with its type in a temporary copy."""
    review, classified = set(), set()
    with path.open('rb') as f:
        for row in f:
            if b'"Review"' in row or b'"classified"' in row:
                t = json.loads(row)
                name = t.get('str')
                if not isinstance(name, dict):
                    continue
                if name == {'pre': 0, 'str': 'Review'}:
                    review.add(t['in'])
                if name['pre'] in review and name['str'] == 'classified':
                    classified.add(t['in'])
    with path.open('r+b') as f:
        f.seek(max(0, path.stat().st_size - 65536))
        tail = f.read()
        raw = tail.rstrip().splitlines()[-1]
        last = json.loads(raw)
        guard('thm' in last and last['thm']['name'] in classified,
              'expected Review.classified at end')
        guard(last['thm']['value'] != last['thm']['type'], 'control would be unchanged')
        last['thm']['value'] = last['thm']['type']
        f.seek(-len(tail) + tail.rfind(raw), 2)
        f.write(json.dumps(last, separators=(',', ':')).encode() + b'\n')
        f.truncate()


def main(exe, src):
    data = src / 'proof.ndjson'
    expected = json.loads((src / 'hashes.json').read_bytes())
    for name in ['proof.ndjson', 'nanoda.json', 'readback.txt']:
        guard(sha(src / name) == expected[name], name)
    guard(json.loads((src / 'nanoda.json').read_bytes()) == config(), 'unexpected Nanoda settings')
    original = readback(src / 'readback.txt')
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        path = d / 'proof.ndjson'
        shutil.copyfile(data, path)
        (d / 'nanoda.json').write_text(json.dumps(config()), encoding='utf8')
        (d / 'readback.txt').touch()
        env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}
        env['RUST_BACKTRACE'] = '0'

        def run():
            return subprocess.run([exe, 'nanoda.json'], cwd=d, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding='utf8', errors='replace')

        digest = sha(path)
        guard(digest == expected['proof.ndjson'], 'copy changed')
        print('Nanoda SHA256', sha(exe))
        print('Proof SHA256', digest, flush=True)
        good = run()
        print('Original', good.returncode, good.stdout.strip()[:400], flush=True)
        guard(good.returncode == 0 and re.fullmatch(SUCCESS, good.stdout.strip()),
              'original did not validate')
        guard(readback(d / 'readback.txt') == original, 'declaration readback mismatch')
        print('Matching declaration readback.', flush=True)
        invalidate(path)
        bad = run()
        print('Invalid control', bad.returncode, bad.stdout.strip()[:650])
        guard(bad.returncode != 0 and 'with no errors' not in bad.stdout
              and 'self.def_eq(u, v)' in bad.stdout, 'expected a type comparison failure')
        guard(sha(data) == digest, 'export changed')
        print('Original accepted, modified temporary copy rejected.')


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        raise SystemExit('usage: portable.py NANODA [DIRECTORY_WITH_PROOF]')
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve() if len(sys.argv) == 3
         else Path(__file__).resolve().parent)

"""Replay and export Review.classified from a completed physical/check.py audit.

python -B physical/criterion/export.py physical/build/all physical/build/cross
The second directory must be new. See the included reproduction guide.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent)]
import check as ck
from portable import AXIOMS, SUCCESS, config, guard, readback, sha

REVISIONS = {
    'nanoda': '7aa17cf6d5aca6a298db935f5a317076db2d1e25',
    'exporter': '076e8e57707e813375e8f9da8bf989799ace9680',
    'lean4lean': '0048ed71e784ecb5344de3c056cc415e8564f016',
    'mathlib': '5ed2965256430c3649e86755f9576b54eca72435'}
home, lean, math = ck.home.resolve(), ck.lean.resolve(), ck.math.resolve()
ext = '.exe' if os.name == 'nt' else ''
checker = Path(os.environ.get('CUBE_CHECKER', lean.with_name('leanchecker' + lean.suffix))).resolve()
driver = home / 'lean4lean/.lake/build/bin' / ('criterioncheck' + ext)
exporter = home / 'exporter/.lake/build/bin' / ('lean4export' + ext)
nanoda = home / 'nanoda/target/release' / ('nanoda_bin' + ext)
control = here / 'portable.py'


def dump(p, doc):
    p.write_text(json.dumps(doc, ensure_ascii=False, indent=2) + '\n', encoding='utf8')


def verify(obj):
    receipt = obj / 'final.json'
    audit = json.loads(receipt.read_bytes())
    modules = set(ck.modules(ck.root_modules + ['Classified']))
    guard({'Classified', 'Classification', 'PowerCriterion', 'DeterministicLimit',
           'Question', 'Link', 'Seal'} <= modules, 'missing statement or proof')
    guard(modules == set(audit['objects']) == {p.stem for p in obj.glob('*.olean')},
          'module inventory')
    guard(modules == {Path(f).stem for f in audit['files']}, 'source inventory')
    guard(audit['script'] == sha(ck.base / 'check.py'), 'check.py changed')
    guard(audit['executables'] == {p.name: sha(p) for p in [lean, checker]}, 'Lean tools changed')
    guard(ck.deps('Question') == ['TwoHalves', 'RatioLimit'], 'unexpected certificate imports')
    guard(ck.deps("Classified") == ["Classification"], "unexpected theorem imports")
    guard(ck.deps("Classification") == ["PowerCriterion", "DeterministicLimit"],
          "unexpected classification imports")
    for mod, expected in [("Classified", ["Classification"]),
                          ("Classification", ["PowerCriterion", "DeterministicLimit"]),
                          ("Question", ["TwoHalves", "RatioLimit"])]:
        imports = re.findall(r"^\s*import\s+([^\n]+)", ck.source(mod).read_text(encoding="utf8"), re.M)
        guard([line.strip() for line in imports] == expected, mod + " full import list")
    for m in modules:
        guard(audit['files'][m + '.lean']['sha256'] == sha(ck.source(m)), m + ' source changed')
        guard(audit['objects'][m] == sha(obj / (m + '.olean')), m + ' object changed')
    replayed = []
    for replay in audit['replays']:
        names = re.findall(r'^replaying (\S+)', replay['output'], re.M)
        guard(replay['code'] == 0 and sorted(names) == sorted(replay['modules']), 'kernel replay')
        replayed.extend(names)
    guard(sorted(replayed) == sorted(modules), 'kernel inventory')
    theorem = audit['files']['Classified.lean']['output'].strip()
    match = re.fullmatch(r"'Review\.classified' depends on axioms: \[([^\]]+)\]", theorem)
    guard(match and sorted(match[1].split(', ')) == sorted(AXIOMS), 'unexpected axioms')
    for name, rev in REVISIONS.items():
        repo = math if name == 'mathlib' else home / name

        def git(*args):
            return subprocess.check_output(['git', *args], cwd=repo, encoding='utf8').strip()

        guard(git('rev-parse', 'HEAD') == rev, name + ' revision')
        guard(not git('status', '--porcelain', '--untracked-files=no'), name + ' tracked changes')
    for file in ['CriterionDriver.lean', 'criterion.toml']:
        guard(sha(here / file) == sha(home / 'lean4lean' / file), 'driver mismatch ' + file)
    scripts = [ck.source(m) for m in ['Question', 'Link', 'Seal', 'Classification', 'Classified',
                                        'PowerCriterion', 'DeterministicLimit']]
    scripts += [here / file for file in ['CriterionDriver.lean', 'criterion.toml',
                                         'export.py', 'portable.py', 'rebuild.py']]
    return dict(revisions=REVISIONS, receipt=sha(receipt), modules=audit['objects'],
                inputs={f: row['sha256'] for f, row in audit['files'].items()},
                source={p.name: sha(p) for p in scripts + [Path(ck.__file__)]},
                executables={p.name: sha(p) for p in [lean, checker, driver, exporter, nanoda]})


def check_replay(log):
    lines = log.splitlines()
    timing = (r'Classified:(?:(?:defn|thm|opaque|axiom)Decl [^\s:]+|quotDecl|'
              r'(?:induct|mutualDefn)Decl \[[^\r\n:]+\]): lean4lean took [0-9]+')
    guard(lines and re.fullmatch(r'Review\.classified, fresh replay, [1-9][0-9]* additions', lines[-1]),
          'expected fresh replay summary')
    for line in lines[:-1]:
        guard(re.fullmatch(timing, line), 'unexpected Lean4Lean output: ' + line[:500])


def main(obj, out):
    before = verify(obj)
    out.mkdir(parents=True)
    dump(out / 'tools.json', before)
    libs = [obj, math / '.lake/build/lib/lean']
    libs += [p / '.lake/build/lib/lean' for p in sorted((math / '.lake/packages').iterdir())]
    env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}
    env.update(PATH=str(lean.parent) + os.pathsep + env['PATH'], LEAN_NUM_THREADS='4',
               LEAN_PATH=os.pathsep.join(map(str, libs)))

    def checked(cmd, folder, filename):
        with (out / filename).open('wb') as log:
            result = subprocess.run(cmd, cwd=folder, env=env, stdout=log, stderr=subprocess.STDOUT)
        text = (out / filename).read_text(encoding='utf8').strip()
        print(filename, result.returncode, text[:1000], flush=True)
        result.check_returncode()
        return text

    def fresh():
        check_replay(checked([driver], obj, 'lean4lean.log'))

    def rust():
        proof = out / 'proof.ndjson'
        with proof.open('wb') as f, (out / 'export.log').open('wb') as log:
            subprocess.run([exporter, 'Classified', '--', 'Review.classified'], cwd=obj, env=env,
                           stdout=f, stderr=log, check=True)
        print('export bytes', proof.stat().st_size, flush=True)
        dump(out / 'nanoda.json', config())
        (out / 'readback.txt').touch()
        status = checked([nanoda, 'nanoda.json'], out, 'nanoda.log')
        guard(re.fullmatch(SUCCESS, status), 'Nanoda status')
        readback(out / 'readback.txt')

    with ThreadPoolExecutor(2) as pool:
        jobs = [pool.submit(f) for f in [fresh, rust]]
        for job in jobs:
            job.result()
    guard(before == verify(obj), 'inputs changed during cross-check')
    hashes = {p.name: sha(p) for p in sorted(out.iterdir()) if p.is_file()}
    dump(out / 'hashes.json', hashes)
    status = checked([sys.executable, '-I', '-B', control, nanoda, out], out, 'control.log')
    guard('self.def_eq(u, v)' in status and
          status.endswith('Original accepted, modified temporary copy rejected.'), 'negative control')
    guard(all(sha(out / name) == digest for name, digest in hashes.items()), 'output changed')
    hashes['control.log'] = sha(out / 'control.log')
    dump(out / 'hashes.json', hashes)
    print('Cross-check OK', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: export.py FINAL_OBJECT_DIRECTORY NEW_OUTPUT_DIRECTORY')
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())

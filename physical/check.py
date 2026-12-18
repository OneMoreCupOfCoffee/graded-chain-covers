"""Compile proof modules using a local Lean 4.34.0 installation and built Mathlib."""
from pathlib import Path
import os,subprocess,sys,re,tempfile,hashlib,json,datetime
base = Path(__file__).resolve().parent
home = Path(os.environ.get('CUBE_TOOLCHAIN', Path.home()/'ch-repro-1216'))
lean = Path(os.environ.get('CUBE_LEAN',home/'lean-4.34.0-windows/bin/lean.exe'))
math = Path(os.environ.get('CUBE_MATHLIB',home/'mathlib'))
bridge=base.parent/'integral'
review=base/'review'
root_modules=['PhysicalScreen','Sight','PhysicalChain','StockOrder','StockProfile','AlignAnchor','ExactHit','Allowance','Nibble','SignedTickets','PieceOrder','WindowTable','CellLibrary']
def source(mod):
    roots=[base,review]+[base.parent/r for r in ('reverse','integral','assemble','tickets','bridge','orient','circulation','bandsampler','formal')]
    paths=[r/(mod+'.lean') for r in roots if (r/(mod+'.lean')).is_file()]
    if mod=='Draw':paths=[p for p in paths if p.parent.name=='physical']
    if mod=='Transport':paths=[p for p in paths if p.parent.name=='circulation']
    if mod=='Schedule':paths=[p for p in paths if p.parent.name=='reverse']
    if len(paths)!=1:raise ValueError((mod,paths))
    return paths[0]
def deps(mod):
    return [d for d in re.findall(r'^import (\w+)',source(mod).read_text(encoding='utf8'),re.M)
            if d not in ['Mathlib','Lean','Std','Init']]
def modules(names):
    mods=[]
    def visit(m):
        if m in mods:return
        for d in deps(m):visit(d)
        mods.append(m)
    for m in names:visit(m)
    return mods
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def build(mods,dst,checked,record='full-replay.json'):
    libs = [dst, math/'.lake/build/lib/lean']
    libs += [p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir())]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in libs if p.is_dir()))
    log = dict(time=datetime.datetime.now().astimezone().isoformat(),files={},
               lean=subprocess.check_output([lean,'--version'],text=True).strip(),
               mathlib='CUBE_MATHLIB', options=['-j3','-DwarningAsError=true'])
    def run_one(mod):
        p = source(mod)
        code = p.read_text(encoding='utf-8')
        proc=subprocess.run([lean,*log['options'],'-o',dst/(mod+'.olean'),p.name],
             cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        print(p.name,proc.returncode,flush=True)
        if proc.returncode:
            print(proc.stdout,flush=True)
            sys.exit(proc.returncode)
        reports=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",proc.stdout,re.M)
        commands=re.findall(r'^#print axioms\s+(\S+)',code,re.M)
        if checked and (len(reports)!=len(commands) or (not commands and mod!='Question') or
              any(name!=q and not name.endswith('.'+q) for (name,_),q in zip(reports,commands)) or
              {a.strip() for _,axs in reports for a in axs.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'} or
              re.search(r'\b(sorry|admit|unsafe|native_decide|axiom)\b',code,re.M)):
            raise SystemExit('Review '+p.name+'\n'+proc.stdout)
        log['files'][p.name]=dict(sha256=sha(p),checks=len(commands),output=proc.stdout)
    if checked:
        from concurrent.futures import ThreadPoolExecutor
        jobs = {}
        def gated(mod, deps):
            for dep in deps:
                jobs[dep].result()
            run_one(mod)
        with ThreadPoolExecutor(max_workers=4) as pool:
            for mod in mods:
                p=source(mod)
                deps=[name for name in re.findall(r'^import (\w+)',p.read_text(encoding='utf-8'),re.M) if name in mods]
                if not all(dep in jobs for dep in deps):
                    raise ValueError('module order: '+mod)
                jobs[mod]=pool.submit(gated,mod,deps)
            for job in jobs.values():
                job.result()
        log['files']={mod+'.lean':log['files'][mod+'.lean'] for mod in mods}
    else:
        for mod in mods:
            run_one(mod)
    if checked:
        print(sum(t['checks'] for t in log['files'].values()),'axiom reports')
        (base/record).write_text(json.dumps(log,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')

def audit(dst,names,tag):
    dst=dst.resolve()
    dst.mkdir(parents=True,exist_ok=True)
    receipt=dst/(tag+'.json')
    if receipt.exists(): raise ValueError('use a fresh output directory')
    used=modules(names)
    inputs={m:sha(source(m)) for m in used}
    prior={}
    if tag=='final' and (dst/'stage.json').exists():
        prior=json.loads((dst/'stage.json').read_bytes())
        for name,row in prior['files'].items():
            m=Path(name).stem
            if inputs[m]!=row['sha256'] or sha(dst/(m+'.olean'))!=prior['objects'][m]:
                raise ValueError('stage modified '+m)
    elif list(dst.glob('*.olean')): raise ValueError('expected empty directory')
    extra=[m for m in used if m+'.lean' not in prior.get('files',{})]
    print(len(used),'modules,',len(extra),'to build',flush=True)
    build(extra,dst,True,dst/(tag+'-compiler.json'))
    report=json.loads((dst/(tag+'-compiler.json')).read_bytes())
    if prior:
        if report['lean']!=prior['lean']:raise ValueError('Lean changed')
        report['files']=prior['files'] | report['files']
    checker=Path(os.environ.get('CUBE_CHECKER',lean.with_name('leanchecker'+lean.suffix)))
    libs=[dst,math/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir()))]
    env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS='3')
    report['objects']={m:sha(dst/(m+'.olean')) for m in used}
    report['replays']=prior.get('replays',[])
    for offset in range(0,len(extra),32):
        group=extra[offset:offset+32]
        v=subprocess.run([checker,'-v',*group],cwd=dst,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        print('kernel',len(group),group[-1],v.returncode,flush=True)
        if v.returncode or sorted(re.findall(r'^replaying (\S+)',v.stdout,re.M))!=sorted(group):
            raise ValueError(v.stdout[-1800:])
        report['replays'].append(dict(modules=group,output=v.stdout,code=v.returncode))
    if sorted(m for group in report['replays'] for m in group['modules'])!=sorted(used): raise ValueError('inventory')
    report['executables']={p.name:sha(p) for p in [lean,checker]}
    if prior and prior['executables']!=report['executables']:raise ValueError('tools changed')
    for m,d in inputs.items():
        if d!=sha(source(m)) or d!=report['files'][m+'.lean']['sha256'] or sha(dst/(m+'.olean'))!=report['objects'][m]:
            raise ValueError('inputs changed '+m)
    report['script']=sha(Path(__file__))
    receipt.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    print(tag,len(used),'modules', sum(r['checks'] for r in report['files'].values()),'reports',flush=True)
if __name__=='__main__':
    tag='stage' if '--stage' in sys.argv else 'final'
    audit(Path(sys.argv[1]),root_modules+(['Seal'] if tag=='final' else []),tag)

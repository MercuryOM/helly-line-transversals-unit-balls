"""Compile the H03 proof in a new directory, then export and check its closure."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
import inventory

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(p,obj):
    p.write_text(json.dumps(obj,indent=2,ensure_ascii=False),'utf8')

def main():
    if not __debug__:
        raise RuntimeError("Run without -O or -OO")
    root=Path(__file__).resolve().parent
    manifest=(root/'SHA256SUMS').read_text('utf8').splitlines()
    frozen={n:h for h,n in (line.split(None,1) for line in manifest)}
    for n,h in frozen.items():
        assert Path(n).name==n and sha(root/n)==h,n
    lock=json.loads((root/'lock.json').read_text('utf8'))
    tools=Path(os.environ.get('HELLY_BIN',Path.home()/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin')).resolve()
    pkgs=Path(os.environ.get('HELLY_PACKAGES',root/'.lake/packages')).resolve()
    out=Path(tempfile.mkdtemp(prefix='check-',dir=root))
    print('Output',out,flush=True)
    deps=[]
    revs={}
    for name,rev in lock['deps'].items():
        p=pkgs/name
        got=subprocess.check_output(['git','--no-optional-locks','-C',str(p),'rev-parse','HEAD'],text=True).strip()
        assert got==rev,(name,got,rev)
        revs[name]=got
        q=p/'.lake/build/lib/lean'
        if name=='Cli' and not q.is_dir(): continue  # not imported by this proof
        assert q.is_dir(),q
        deps.append(q)
    env=dict(os.environ,LEAN_NUM_THREADS='2',RAYON_NUM_THREADS='2',TEMP=str(out),TMP=str(out),
             TMPDIR=str(out),LEAN_PATH=os.pathsep.join(map(str,[out,*deps])),
             PATH=str(tools)+os.pathsep+os.environ['PATH'])
    for k in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS'):
        env.pop(k,None)
    suffix='.exe' if os.name=='nt' else ''
    exe={t:tools/(t+suffix) for t in ['lean','leanexport','leanchecker']}
    if '--ron' in sys.argv[1:]:
        exe['con-ron']=Path(os.environ.get('HELLY_RON',tools/('con-ron'+suffix))).resolve()
    save(out/'environment.json',dict(tools={n:sha(p) for n,p in exe.items()},packages=revs,
        path=env['LEAN_PATH'],python=sys.version,threads=2,manifest=sha(root/'SHA256SUMS')))
    def run(tool,args,name):
        cmd=[str(exe[tool]),*args]
        start=time.monotonic()
        with (out/name).open('wb') as stdout,(out/(name+'.err')).open('wb') as stderr:
            res=subprocess.run(cmd,cwd=out,env=env,stdout=stdout,stderr=stderr)
        with (out/'commands.jsonl').open('a',encoding='utf8') as f:
            print(json.dumps(dict(command=cmd,output=name,exit=res.returncode,
                  seconds=round(time.monotonic()-start,3))),file=f)
        print(name,res.returncode,flush=True)
        res.check_returncode()
    run('lean',['--version'],'version.log')
    assert lock['commit'] in (out/'version.log').read_text('utf8')
    modules={k[:-5] for k in frozen if k.endswith('.lean')}
    assert len(modules)==43
    imports={}
    for m in sorted(modules):
        name=m+'.lean'
        shutil.copyfile(root/name,out/name)
        assert sha(out/name)==frozen[name]
        assert not any((p/(m+'.olean')).exists() for p in [*deps,tools.parent/'lib/lean']),m
        imports[m]=re.findall(r'^import\s+(\S+)',(out/name).read_text('utf8'),re.M)
        assert all(x in modules or x.startswith('Mathlib.') for x in imports[m])
    save(out/'imports.json',imports)
    done=set()
    ax={}
    while done!=modules:
        batch=sorted(n for n in modules-done if set(imports[n])&modules<=done)
        assert batch
        for n in batch:
            run('lean',['-j2','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false','-o',n+'.olean',n+'.lean'],n+'.log')
            s=(out/(n+'.log')).read_text('utf8')
            assert not re.search('sorryAx|_native|trustCompiler|ofReduce|error:|declaration uses .sorry',s)
            ax.update(dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)))
            done.add(n)
    targets=lock['targets']
    save(out/'axioms.json',ax)
    assert set(targets)==set(ax),set(targets)^set(ax)
    assert all(set(a.split(', '))<={'propext','Classical.choice','Quot.sound'} for a in ax.values())
    run('leanexport',['H03','--',*targets],'proof.jsonl')
    doc=out/'proof.jsonl'
    run('leanchecker',['--from-export',doc.name],'kernel.log')
    if 'con-ron' in exe:
        run('con-ron',['--verified','--jobs=2',doc.name],'ron.log')
    inventory.inventory(doc,targets,True)
    result=json.loads((out/'proof-inventory.json').read_text('utf8'))
    assert all('value' in t and 'type' in t for t in result['targets'].values())
    for m in modules:
        assert sha(out/(m+'.lean'))==frozen[m+'.lean']
    save(out/'passed.json',dict(modules=len(done),targets=targets,sha256=sha(doc),
         bytes=doc.stat().st_size,records=sum(result['records'].values()),axioms=result['special']['axiom'],
         checkers=[k for k in exe if k in ('leanchecker','con-ron')]))
    print('PASS',sha(doc))

if __name__=='__main__':
    main()


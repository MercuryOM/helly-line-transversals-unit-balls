"""Run with python -B audit.py. Rebuild all project sources and replay the target closure."""
import sys, pathlib, subprocess as sp, json, hashlib, time, re, shutil
if not __debug__: raise RuntimeError("Do not disable assertions")
sys.dont_write_bytecode=True
sys.argv.append('--clean')
import build
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
out=build.out
print('clean',out,flush=True)
start=time.monotonic()
root=build.root
modules=sorted(x.stem for x in root.glob('*.lean'))
files=[m+'.lean' for m in modules]+['build.py','audit.py','lean-toolchain']
def sha(path):
 return hashlib.sha256(path.read_bytes()).hexdigest()
def hashes(base):
 return {n:sha(base/n) for n in files}
src=hashes(root)
for f in files: shutil.copyfile(root/f,out/f)
assert src==hashes(out)
deps={}
for m in modules:
 imports=re.findall(r'^import\s+(\S+)',(out/(m+'.lean')).read_text(encoding='utf8'),re.M)
 deps[m]={j for j in imports if not j.startswith('Mathlib.')}
 assert deps[m]<=set(modules)
todo=set(modules)
running={}
done=set()
with ThreadPoolExecutor(3) as pool:
 while todo or running:
  for m in sorted(todo):
   if deps[m]<=done:
    todo.remove(m)
    running[pool.submit(build.build,m)]=m
  assert running
  for job in wait(running,return_when=FIRST_COMPLETED).done:
   m=running.pop(job)
   if not job.result():sys.exit(1)
   done.add(m)
assert src==hashes(root)==hashes(out)
checked={}
warnings={}
for m in modules:
 s=(out/(m+'.log')).read_text(encoding='utf8')
 if 'warning' in s: warnings[m]=len(re.findall(r'warning.*?:',s))
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
  assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
  checked[name]=ax
names=['HB.'+x for x in 'helly_balls exactHelly three_dimensional familyUpper sharpFamily sharpLower apart_iff line_iff upper orderedHelly lower excluded sweep clash together Frame.pair two_slices rescue'.split()]
assert all(x in checked for x in names)
def run(args,**kwargs):
 return sp.run([str(build.bin/args[0]),*args[1:]],env=build.env,cwd=out,check=True,**kwargs)
report=dict(lean=run(['lean.exe','--version'],capture_output=True).stdout.decode().strip(),
 sourceSHA256=src,axioms=checked,modules=modules,warnings=warnings,seconds=round(time.monotonic()-start,2))
def save():
 (out/'audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
save()
print("CLEAN OK",len(modules),len(checked),flush=True)
export=out/'proof.jsonl'
with export.open('wb') as f,(out/'export.log').open('wb') as err:
 run(['leanexport.exe','HellyBalls','--',*names],stdout=f,stderr=err)
print("export",export.stat().st_size,flush=True)
with (out/'replay.log').open('wb') as log:
 replay=run(['leanchecker.exe','--silent','--from-export',str(export)],stdout=log,stderr=sp.STDOUT)
assert src==hashes(root)==hashes(out)
report.update(replay='leanchecker --silent --from-export',exitCode=replay.returncode,targets=names,
 exportBytes=export.stat().st_size,exportSHA256=sha(export),totalSeconds=round(time.monotonic()-start,2))
save()
print("REPLAY OK",flush=True)
if '--keep' not in sys.argv:export.unlink()

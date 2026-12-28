# Adapted from Trust1227/Helly/inventory.py for the new target sets.
import json,re,hashlib
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,d):p.write_text(json.dumps(d,indent=2),'utf8')
from collections import Counter
from array import array
def read(p):return json.loads(p.read_text('utf8'))
def inventory(doc,targets,graph):
 out=doc.parent
 print('inventory',doc.name,flush=True)
 names={0:''}
 special={}
 c=Counter()
 thms={}
 ids={}
 seen=set()
 a,b,u,z=[array('i') for _ in range(4)]
 edges={}
 def visit(*roots):
  stack=list(roots)
  used=set()
  found=set()
  while stack:
   i=stack.pop()
   if i<0 or i in used:continue
   used.add(i)
   if z[i]:found.add(names[z[i]])
   stack.extend((a[i],b[i],u[i]))
  return found
 with doc.open('rb') as f:
  for line in f:
   if b'"il":' in line:continue
   if not graph and b'"ie":' in line:continue
   j=json.loads(line)
   if 'ie' in j:
    i=j.pop('ie')
    assert i==len(a)
    k,v=next(iter(j.items()))
    x=y=w=-1
    name=0
    if k=='const':name=v['name']
    elif k=='proj':name=v['typeName'];x=v['struct']
    elif k=='app':x,y=v['fn'],v['arg']
    elif k in ['forallE','lam','letE']:x,y,w=v['type'],v['body'],v.get('value',-1)
    else:assert k in ['sort','natVal','strVal','bvar'],k
    a.append(x);b.append(y);u.append(w);z.append(name)
    continue
   if 'in' in j:
    v=j.get('str',j.get('num'))
    parent=names[v['pre']]
    names[j['in']]=(parent+'.' if parent else '')+str(v.get('str',v.get('i')))
    continue
   k,v=next(iter(j.items()))
   if k=='meta':meta=v;continue
   assert k in ['inductive','axiom','quot','def','thm','opaque'],k
   assert b'"isUnsafe":true' not in line and b'"isPartial":true' not in line
   c[k]+=1
   if k=='def':assert v['safety']=='safe'
   group=(v['types']+v['ctors']+v['recs']) if k=='inductive' else [v]
   roots=[]
   for decl in group:
    n=names[decl['name']]
    assert n not in seen,n
    seen.add(n)
    if k in ['axiom','quot','opaque']:special.setdefault(k,[]).append(n)
    if k=='thm' and n in targets:
     thms[n]=decl
     if n=='HB.exactHelly':oldline=line
    roots.append(decl['type'])
    if 'value' in decl:roots.append(decl['value'])
    for r in decl.get('rules',[]):roots.append(r['rhs'])
   if graph:
    used=visit(*roots)
    n0=names[group[0]['name']]
    edges[n0]=sorted(used)
    for decl in group:ids[names[decl['name']]]=n0
 assert set(thms)==set(targets),set(targets)-set(thms)
 assert set(special['axiom'])=={'propext','Quot.sound','Classical.choice'}
 assert not [n for n in seen if re.search('sorryAx|ofReduceBool|ofReduceNat|trustCompiler|native_decide|Lean.ofReduce',n)]
 summary=dict(meta=meta,records=c,names=len(seen),bytes=doc.stat().st_size,sha256=sha(doc),special=special,targets=thms)
 save(out/(doc.stem+'-inventory.json'),summary)
 print(c,special,len(thms),flush=True)
 if graph:
  assert not set(x for xs in edges.values() for x in xs)-seen
  focus=['H03.preserveOrder','H03.forgetOrder','OrderAudit.obstruction','OrderAudit.threshold','HB.exactHelly','HB.helly_balls','HB.sharpFamily','HB.familyUpper','HB.orderedHelly','HB.lower','Independent.threshold','Independent.uniform']
  key=['HB.'+k for k in 'upper majority voteStep alignedRows orderedHelly sweep best together transfer improve clash lower excluded rescue deleteOuter deleteCenter sharpFamily sharpLower line_iff apart_iff exactHelly familyUpper'.split()]+['FourBalls.neighbors','FourBalls.Cert.TI.accepted','FourBalls.Cert.TII.accepted',"Convex.helly_theorem'"]
  def walk(n):
   todo=[n]
   done=set()
   while todo:
    y=ids[todo.pop()]
    if y in done:continue
    done.add(y);todo.extend(edges[y])
   return done
  def relevant(n):return any(prefix in n for prefix in ['H03.','HB.','FourBalls.','Independent.','OrderAudit.'])
  def short(n):return relevant(n) and not re.search(r'(_proof_|_aux_|_match_|\.match_|\._|_eq_|\.eq_|\.proof_|\.eq_def|\.eq_unfold)',n)
  details={}
  ax=read(out/'axioms.json')
  key+=['HB.boundaryRows','OrderAudit.obstruction','OrderAudit.sufficient','OrderAudit.reads_iff']
  for n in targets:
   done=walk(n)
   axioms=sorted(set(special['axiom'])&done)
   if n in ax:assert set(axioms)==set(ax[n].split(', ')),n
   details[n]=dict(records=len(done),axioms=axioms,critical=[x for x in key if x in done])
   if n in focus:
    print(n,details[n],flush=True)
    details[n]['local']=sorted(x for x in done if short(x))
  save(out/(doc.stem+'-closures.json'),details)
  save(out/(doc.stem+'-direct.json'),{n:xs for n,xs in edges.items() if short(n)})
  for theorem in ['H03.preserveOrder','H03.forgetOrder']:
   reached=walk(theorem)
   assert {'OrderAudit.threshold','OrderAudit.obstruction','OrderAudit.sufficient','HB.sharpFamily','HB.orderedHelly','FourBalls.Cert.TI.accepted','FourBalls.Cert.TII.accepted'} <= reached
   assert not any(x.startswith('Independent.') for x in reached)
  assert 'HB.orderedHelly' not in walk('OrderAudit.obstruction')
  if 'HB.helly_balls' in targets:assert walk('HB.helly_balls')>=set(key[:-4])
  assert not set(['FourBalls.neighbors','HB.upper','HB.sweep']) & walk('HB.sharpFamily')
  if 'HB.familyUpper' in targets:assert not set(['HB.lower','HB.sharpFamily']) & walk('HB.familyUpper')
 return

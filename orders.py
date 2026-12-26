"""Finite consistency checks for Upper.md. No geometry or topology is assumed to be verified here."""
from itertools import permutations,combinations
def clas(p):return min(p,p[::-1])
def pair(i,j):return tuple(sorted([i,j]))
def edges(p):
    e=pair(p[0],p[-1])
    return {(e,pair(i,j)) for i,j in zip(p,p[1:])}
def dist_bad(p,r):
    return any((b,a) in edges(r) for a,b in edges(p))
A=tuple('ABCD')
d={clas(p) for p in permutations(A) if dist_bad(A,p)}
# XYZU -> XUYZ, with either line taken first and either orientation.
other=set()
for p in permutations(A):
    q=p[0],p[3],p[1],p[2]
    if clas(p)==A:other.add(clas(q))
    if clas(q)==A:other.add(clas(p))
ok={clas(p) for p in permutations(A)}-d-other
assert len(d)==len(other)==len(ok)==4
assert ok==set(map(tuple,['ABCD','ACBD','ABDC','BACD']))
print('four-label remaining:',sorted(''.join(p) for p in ok))
base=tuple(range(6))
def drop(p,i):return clas(tuple(x for x in p if x!=i))
def agree(p):return {i for i in base if drop(base,i)==drop(p,i)}
cand={p:f for p in permutations(base) if p==clas(p) and p!=base and len(f:=agree(p))>=2}
assert len(cand)==5 and all(len(f)==2 for f in cand.values())
triples=[r for r in combinations(cand,3) if len(set.union(*(cand[p] for p in r)))==6]
assert len(triples)==1
for triple in triples:
    for p,r in combinations(triple,2):
        keep=cand[p]|cand[r]
        assert dist_bad(tuple(i for i in p if i in keep),tuple(i for i in r if i in keep))
print('359 nonidentity six-label classes, 5 covering >=2 deletions, 1 triple covers all, all three pairs forbidden by distance inequalities.')

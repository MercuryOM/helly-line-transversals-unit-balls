"""Exact 3D example, coordinates (z,x,y). Standard library only."""
from fractions import Fraction as Q
from itertools import combinations
import json
T=100
eps=Q(1,10**20)
delta=Q(1,10**12)
c=1-delta
a=1+eps**2/(2*T**2)
labels=['A','B']+list(range(1,7))
groups={1:[1,2,3],-1:[4,5,6]}
sig={t:s for s,g in groups.items() for t in g}
q={t:(-1)**i*Q(4,3) for g in groups.values() for i,t in enumerate(g)}
h=Q(5,3)
C={'A':(0,a,0),'B':(0,-a,0)}
for t in sig:
    r=1-c*eps*t/h
    assert 0<r<1 and 1+q[t]**2==h**2
    C[t]=(T*t,-sig[t]*r/h,q[t]*r/h)
def sub(p,r):return tuple(x-y for x,y in zip(p,r))
def dot(p,r):return sum(x*y for x,y in zip(p,r))
def sq(p):return dot(p,p)
def gap(p,o,v):
    w=sub(p,o)
    return 1-sq(w)+Q(dot(w,v)**2,sq(v))
def line(i):
    if i=='A' or i=='B':
        return (0,(-1 if i=='A' else 1)*eps**2,0),(1,0,0)
    s=sig[i]
    b,d=[j for j in groups[s] if j!=i]
    V=(3*d*delta/q[d]-3*b*delta/q[b])/(d-b)
    Y=3*b*delta/q[b]-b*V
    U=s*(1+delta)
    assert T**2*Y**2<U**2-1
    assert all(c*t-sig[t]*t*U+q[t]*(Y+t*V)>0 for t in sig if t!=i)
    return (0,0,eps*Y),(T,eps*U,eps*V)
sep=min(sq(sub(p,r))-4 for p,r in combinations(C.values(),2))
assert sep>0
report={'centers':C,'min_sep_squared_minus_4':sep,'deletions':{}}
for i in labels:
    o,v=line(i)
    margins={j:gap(p,o,v) for j,p in C.items()}
    assert margins[i]<0 and all(margins[j]>0 for j in C if j!=i)
    report['deletions'][i]=dict(origin=o,direction=v,one_minus_squared_distance=margins)
    print('delete',i,'minimum remaining margin %.4g'%float(min(margins[j] for j in C if j!=i)))
# Global exclusion constants: see Lower.md for the analytic argument.
for s,g in groups.items():
    w=[1,2,1]
    assert sum(wi*q[t] for wi,t in zip(w,g))==sum(wi*t*q[t] for wi,t in zip(w,g))==0
    assert sum(wi*t for wi,t in zip(w,g))==4*g[1]
assert Q(5,3)+1==Q(8,3)
assert 3*Q(3,4)*29<=100
assert 100*Q(4,3)*6/T**2<Q(1,2)
assert Q(4,3)*2*1200**2/T**2==384
assert c+384*eps<1
print('28 strict separations, 56 strict hits, 8 strict misses, exclusion constants PASS')
with open('eight.json','w',encoding='utf8') as f:json.dump(report,f,indent=2,default=str)

"""Construct rational examples in any d>=3. Arguments list dimensions.
Runs in the current Round1 directory. No third-party dependencies."""
from fractions import Fraction as F
from itertools import combinations
import sys,json
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def sq(x):return dot(x,x)
def diff(x,y):return tuple(a-b for a,b in zip(x,y,strict=True))
def inv(A):
    n=len(A)
    M=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        M[i],M[j]=M[j],M[i]
        M[i]=[F(x,M[i][i]) for x in M[i]]
        for j in range(n):
            if i!=j:M[j]=list(diff(M[j],[M[j][i]*x for x in M[i]]))
    return [row[n:] for row in M]
def generate(d):
    assert d>=3
    m=d-2
    k=2*m+1
    N=2*k
    ts=range(1,N+1)
    groups={1:range(1,k+1),-1:range(k+1,N+1)}
    sign={t:s for s,g in groups.items() for t in g}
    h,q,row,weight={},{},{},{}
    for s,g in groups.items():
        for t in g:
            v=[t**(2*j) for j in range(m)]
            b=4*sq(v)-1
            h[t]=F(b+2,b)
            prod=1
            for i in g:
                if i!=t:prod*=t-i
            q[t]=[F((4 if prod>0 else -4)*x,b) for x in v]
            weight[t]=F(b,4*abs(prod))
            row[t]=q[t]+[t*x for x in q[t]]
            assert h[t]**2==1+sq(q[t])
        assert all(sum(weight[t]*row[t][j] for t in g)==0 for j in range(2*m))
    # R=max(-Lambda). |U|<=R. Each |row*w| <= B*R on first k rows.
    g=groups[1]
    B=(1+N)*sum(weight[t] for t in g)/min(weight[t] for t in g)
    inverse=inv([row[t] for t in list(g)[:-1]])
    # Euclidean norm <= sum of absolute values
    C=max(F(1),B*sum(abs(x) for r in inverse for x in r))
    # ||(U,V)||<=4 and <=sqrt(2)*D; (h+1)/2<=4/3
    T=4
    while T*T<=16*C:T*=2
    sol={}
    for i in ts:
        same=[t for t in groups[sign[i]] if t!=i]
        sol[i]=[dot(r,[3*t for t in same]) for r in inv([row[t] for t in same])]
    delta=F(1,4)
    while any(T*T*delta*sq(sol[i][:m])>=2 or any(2*t+delta*dot(row[t],sol[i])<=0 for t in groups[-sign[i]]) for i in ts):delta/=2
    c=1-delta
    eps=F(1,2*N)
    def trial(e):
        a=1+e*e/(2*T*T)
        centers={'A':(0,a,*([0]*m)),'B':(0,-a,*([0]*m))}
        lines={i:((0,p*e**2,*([0]*m)),(1,0,*([0]*m))) for i,p in [('A',-1),('B',1)]}
        for t in ts:
            scale=(1-c*e*t/h[t])/h[t]
            centers[t]=(T*t,-sign[t]*scale,*(scale*x for x in q[t]))
            lines[t]=((0,0,*(e*delta*x for x in sol[t][:m])),(T,sign[t]*(1+delta)*e,*(e*delta*x for x in sol[t][m:])))
        minhit=1
        for i,(o,v) in lines.items():
            for j,p in centers.items():
                w=diff(p,o)
                slack=1-sq(w)+F(dot(w,v)**2,sq(v))
                if i!=j:
                    if slack<=0:return
                    minhit=min(slack,minhit)
                else:assert slack<0
        assert min(sq(diff(x,y)) for x,y in combinations(centers.values(),2))>4
        return dict(d=d,T=T,delta=delta,epsilon=e,C=C,B=B,minhit=minhit,centers=centers,lines=lines)
    while F(4,3)*2*(2*C*N)**2*eps>=delta*T**2:eps/=2
    while not (result:=trial(eps)):eps/=2
    print('d',d,'size',N+2,'T',T,'delta',delta,'eps',eps,'PASS',flush=True)
    with open('rational'+str(d)+'.json','w') as f:json.dump(result,f,indent=2,default=str)
if __name__=='__main__':
    for d in map(int,sys.argv[1:] or [3,4,5,6]):generate(d)


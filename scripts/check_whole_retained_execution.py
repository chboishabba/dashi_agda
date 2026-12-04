"""Integrated bounded public path execution using existing Cut84-88 owners."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from check_cut84_residual import State,Term,Refusal,ResidualObserver,sites,inv,V
from check_cut85_partial_close import route_gate,close_ready
from check_cut87_shared_gram import Demand
from check_cut88_basis_components import select_basis,select_component_observer
from check_cut73_root_ticket import walk

class Budget:
    def __init__(self,cap):self.left=cap;self.paid={}
    def pay(self,tag,n):
        if n>self.left:raise Refusal(tag)
        self.left-=n;self.paid[tag]=self.paid.get(tag,0)+n



def execute(m,terms,program,B,max_active=2,cap=256,optimized=True,closure="capacity"):
    """Finite supplied source program. Refusal never becomes a zero state."""
    if closure not in ("capacity","eager"):raise ValueError("closure policy")
    log=[]
    try:
        S=State(m,(),[(t,{():Q(1)}) for t in terms],B,cap)
        for i,op in enumerate(program):
            old=B.left
            if op[0]=='gate':
                _,axes,A=op
                if optimized and closure=='eager':S,masses,closed=route_gate(S,axes,A,B,max_active,cap)
                else:
                    masses={};closed=()
                    if optimized and len(set(S.active)|set(axes))>max_active:
                        S,masses,closed=close_ready(S,B,cap,keep=axes)
                    S=S.gate(axes,A,B,max_active,cap)
            elif op[0]=='shell':
                _,h=op
                if len(h)!=6*m+1:raise ValueError('explicit full shell table')
                B.pay('shell_table',len(h));S=S.multiplier(lambda s:h[s],B,cap)
                if optimized and closure=="eager":S,masses,closed=close_ready(S,B,cap)
                else:masses={};closed=()
            else:raise ValueError('unsupported operation')
            log.append((i,op[0],S.active,len(S.terms),tuple(closed),old-B.left))
    except Refusal as e:return 'REFUSED',None,log,str(e)
    return 'COMPLETE',S,log,None


def observer(S,groups,B,optimized=True,probe_cap=10000):
    if not optimized:return ResidualObserver(S,groups,B),('original',)
    U,C,d=select_basis(S,B,Demand(observations=1),probe_cap)
    O,e=select_component_observer(U,groups,B,probe_cap)
    return O,(d,e)


def ticket(O,u):
    if not 0<=u<1:raise ValueError('normalized point')
    N=O.read(())
    if not N:return 'ZERO',None
    p,lo,w,_=walk(O.d,N,int(u*N),O.read,O.advance)
    return 'COMPLETE',(p,Q(lo,O.scale),Q(w,O.scale),Q(N,O.scale))


def literal_initial(m,terms,groups):
    r=(1,0,-1)
    return {p:sum(sum(t.value(b) for t in terms)*prod(r[p[g[0] if b>>j&1 else g[1]]] for j,g in enumerate(groups)) for b in range(1<<m))/6**m for p in sites(2*m)}


def literal_step(f,groups,op):
    if op[0]=='gate':
        _,axes,A=op;coords=[j for i in axes for j in groups[i]];es=tuple(sites(len(coords)));idx={e:i for i,e in enumerate(es)}
        def source(p,e):
            q=list(p)
            for j,c in zip(coords,e):q[j]=c
            return tuple(q)
        return {p:sum(A[idx[tuple(p[j] for j in coords)]][i]*f[source(p,e)] for i,e in enumerate(es)) for p in f}
    _,h=op;d=len(next(iter(f)))
    spectral={e:sum(w*prod(V[b][c] for b,c in zip(e,p)) for p,w in f.items())*h[sum((0,1,3)[b] for b in e)] for e in sites(d)}
    return {p:sum(w*prod(inv(b,c) for b,c in zip(e,p)) for e,w in spectral.items()) for p in f}


def main():
    P=tuple(tuple(Q(j==(4 if i==0 else 0 if i==4 else i)) for j in range(9)) for i in range(9));checks=0
    for m in (1,2):
        groups=tuple((i,i+m) for i in range(m));terms=[Term(m),Term(m,[(1,0)],0,Q(-2,3))];h=tuple(Q((-1)**s,s+1) for s in range(6*m+1))
        program=[('gate',(0,),P),('shell',h),('gate',(m-1,),P),('shell',tuple(1/w for w in h))]
        f=literal_initial(m,terms,groups)
        for i,op in enumerate(program):
            f=literal_step(f,groups,op);B=Budget(10**8);status,S,log,reason=execute(m,terms,program[:i+1],B,closure="eager")
            assert status=='COMPLETE' and len(log)==i+1
            for n in range(2*m+1):
                for p in sites(n):
                    O,_=observer(S,groups,B,probe_cap=0)
                    for x in p:O.advance(x)
                    assert Q(O.read(p),O.scale)==sum(w*w for q,w in f.items() if q[:n]==p);checks+=1
            O,_=observer(S,groups,B);status,result=ticket(O,Q(1,2));assert status=='COMPLETE'
            p,lo,w,N=result;assert w==f[p]**2 and lo==sum(v*v for q,v in f.items() if q<p)
        print('small',m,'all stage prefixes PASS',flush=True)
    m=31;groups=tuple((i,i+m) for i in range(m));terms=[Term(m,[(3,0)],4,Q(2,3))]
    h=tuple(Q((-1)**s,s+1) for s in range(6*m+1))
    program=[('gate',(0,),P),('gate',(3,),P),('gate',(3,),P),('shell',h)]
    X=Budget(10**9);Y=Budget(10**9);a,S,base,_=execute(m,terms,program,X,optimized=False);b,U,log,_=execute(m,terms,program,Y,closure="eager")
    assert a==b=='COMPLETE' and S.active==(0,3) and U.active==(0,)
    A,_=observer(S,groups,X,False);C,decision=observer(U,groups,Y)
    def read(p):
        a,c=A.read(p),C.read(p);assert Q(a,A.scale)==Q(c,C.scale);return a
    def advance(x):A.advance(x);C.advance(x)
    N=read(());assert N>0
    walk(2*m,N,N//2,read,advance);assert A.reads==C.reads==125
    print('depth62 complete stage receipts',log,'decisions',decision,'logical original/selected',sum(X.paid.values()),sum(Y.paid.values()),flush=True)
    Z=Budget(10**9);a,T,log,_=execute(m,terms,program,Z);assert a=='COMPLETE' and T.active==S.active
    D,choice=observer(T,groups,Z);A=ResidualObserver(S,groups,Budget(10**9))
    def read2(p):
        a,d=A.read(p),D.read(p);assert Q(a,A.scale)==Q(d,D.scale);return a
    def advance2(x):A.advance(x);D.advance(x)
    N=read2(());walk(2*m,N,N//2,read2,advance2);assert A.reads==D.reads==125
    print('capacity-only dispatch',choice,'all-in logical',sum(Z.paid.values()),flush=True)
    # Refusal is attached to the completed prefix, not a fabricated output.
    a,S,log,why=execute(m,terms,[('gate',(0,),P),('gate',(3,),P)],Budget(10**9),max_active=1)
    assert a=='REFUSED' and S is None and len(log)==1 and why
    assert execute(m,terms,program,Budget(0))[0]=='REFUSED'
    print('PASS',checks,'independent physical prefix masses; 250 matched deep mass reads; explicit incomplete-prefix refusal',flush=True)
if __name__=='__main__':main()

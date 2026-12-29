"""Functional Boolean motif source for the original collective-normal F3 fold.
Johl Brown / DASHI. The two equations are over F3; ALL coordinates are Boolean.
Source/matrix admission and both original fold meters remain separate.
"""
from itertools import product
from check_pnp_f3_normal_fold import normal_fold

def compile_cnf(n,F,cell_cap):
    if type(n) is not int or n<0 or type(cell_cap) is not int or cell_cap<0:raise ValueError("parameters")
    F=tuple(tuple(c) for c in F)
    if any(type(l) is not int or not 1<=abs(l)<=n for c in F for l in c):raise ValueError("literal")
    g=sum(max(0,len(c)-1) for c in F)
    v=n+3*g;r=2*g+len(F);cells=(v+1)*(r+1)
    if cells>cell_cap:return None
    A=[];target=[];gates=[];j=n
    def equation(terms,rhs):
        row=[0]*v
        for coefficient,(a,i,b) in terms:
            rhs-=coefficient*a
            if i>=0:row[i]=(row[i]+coefficient*b)%3
        A.append(row);target.append(rhs%3)
    def variable(i):return (0,i,1)
    def false_lit(l):return (1,l-1,2) if l>0 else (0,-l-1,1)
    for c in F:
        e=(1,-1,0)
        if c:
            e=false_lit(c[0])
            for l in c[1:]:
                b=false_lit(l);z,w,s=j,j+1,j+2;j+=3
                equation(((1,e),(1,b),(-1,variable(z)),(-2,variable(w))),0)
                equation(((1,variable(z)),(1,variable(w)),(1,variable(s))),1)
                gates.append((e,b,z,w,s));e=variable(w)
        equation(((1,e),),0)
    assert j==v and len(A)==r
    cols=tuple(tuple(row[i] for row in A)+(0,) for i in range(v))
    return F,cols,tuple(target),gates,cells

def extend(bits,gates):
    x=list(bits)
    def val(e):a,i,b=e;return (a+(b*x[i] if i>=0 else 0))%3
    for a,b,z,w,s in gates:
        u,v=val(a),val(b)
        assert z==len(x) and w==z+1 and s==w+1 and u in (0,1) and v in (0,1)
        x.extend((u^v,u*v,1-(u^v)-u*v))
    return x

def acquire(n,F,cell_cap=100000,work_cap=100000,algebra_cap=10**9,boundary_width=6,mode="motif"):
    for cap in (cell_cap,work_cap,algebra_cap,boundary_width):
        if type(cap) is not int or cap<0:raise ValueError("cap")
    if mode not in ("motif","direct"):raise ValueError("mode")
    F=tuple(tuple(c) for c in F)
    if type(n) is not int or n<0 or any(type(l) is not int or not 1<=abs(l)<=n for c in F for l in c):raise ValueError("source")
    if mode=="motif":
        S=compile_cnf(n,F,cell_cap)
        if S is None:return dict(status="UNKNOWN",reason="matrix cap",work=0,algebra_work=0,calls=0)
        F,cols,target,gates,cells=S;G=()
    else:
        if n>cell_cap:return dict(status="UNKNOWN",reason="matrix cap",work=0,algebra_work=0,calls=0)
        cols=((0,),)*n;target=();gates=[];cells=n;G=F
    source_target=target
    R=tuple(range(len(cols)));work=algebra=calls=0;bits=[]
    def result(status,**kw):
        return dict(status=status,work=work,algebra_work=algebra,calls=calls,cells=cells,mode=mode,**kw)
    def query(G,R,target):
        nonlocal work,algebra,calls
        h,stats=normal_fold(G,cols,target,0,R,boundary_width=boundary_width,work_cap=work_cap-work,algebra_cap=algebra_cap-algebra)
        work+=stats["work"];algebra+=stats.get("algebra_work",0);calls+=1
        if h is None:return None
        assert h[1:]==(0,0)
        return h[0]
    def restrict(G,i,b):
        lit=(i+1) if b else -(i+1)
        return tuple(tuple(l for l in c if l!=-lit) for c in G if lit not in c)
    N=query(G,R,target)
    if N is None:return result("UNKNOWN",reason="fold")
    if N==0:return result("EMPTY",count=0)
    original=N
    for i in range(n):
        R=R[1:]
        z=query(restrict(G,i,0),R,target)
        if z is None:return result("UNKNOWN",reason="reopen")
        assert 0<=z<=N
        b=int(z==0);bits.append(b);G=restrict(G,i,b)
        if b:target=tuple((t-a)%3 for t,a in zip(target,cols[i][:-1]))
        else:N=z
    assert N==1
    x=extend(bits,gates)
    assert all(any(bits[abs(l)-1]==int(l>0) for l in c) for c in F)
    if mode=="motif":
        assert all(sum(col[j]*b for col,b in zip(cols,x))%3==rhs for j,rhs in enumerate(source_target))
    return result("WITNESS",count=original,model=bits,lift=x)


def spectral_motif():
    # The actual 27-point affine chart parameterizes a,b,w, with
    # z=a+b-2w and s=1-z-w. The original Boolean guards select four.
    S=[]
    for a,b,w in product(range(3),repeat=3):
        z=(a+b-2*w)%3;s=(1-z-w)%3
        if all(x<2 for x in (a,b,w,z,s)):S.append((a,b,w))
    assert len(S)==4
    from collections import Counter
    energy=Counter()
    for k in product(range(3),repeat=3):
        h=[sum(sum(a*b for a,b in zip(k,x))%3==j for x in S) for j in range(3)]
        a,b=h[0]-h[2],h[1]-h[2]
        energy[a*a-a*b+b*b]+=1
    assert 0 not in energy and sum(k*v for k,v in energy.items())==27*4
    return dict(sorted(energy.items()))

def campaign():
    cases=points=positive=negative=0;totals={mode:[0,0,0] for mode in ("motif","direct")}
    samples=[(0,()),(0,((),)),(3,((1,-2,3),)),(2,((1,1,-1),)),(2,((1,),(-1,)))]
    signed=[tuple((i+1)*s for i,s in enumerate(signs)) for signs in product((1,-1),repeat=2)]
    samples.extend((2,tuple(c for i,c in enumerate(signed) if mask>>i&1)) for mask in range(16))
    from random import Random
    rng=Random(369100)
    for _ in range(40):
        n=rng.randrange(1,5);F=tuple(tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(0,4)))
        samples.append((n,F))
    for n,F in samples:
        count=sum(all(any(x[abs(l)-1]==int(l>0) for l in c) for c in F) for x in product(range(2),repeat=n))
        points+=2**n;cases+=1;positive+=bool(count);negative+=not count
        for mode in totals:
            a=acquire(n,F,mode=mode)
            assert a["status"]==("WITNESS" if count else "EMPTY") and a["count"]==count,(n,F,mode,a,count)
            for j,k in enumerate(("work","algebra_work","calls")):totals[mode][j]+=a[k]
    assert acquire(3,((1,2,3),),cell_cap=0)["status"]=="UNKNOWN"
    assert acquire(3,((1,2,3),),algebra_cap=0)["status"]=="UNKNOWN"
    assert acquire(3,((1,2,3),),work_cap=0)["status"]=="UNKNOWN"
    return dict(cases=cases,points=points,positive=positive,negative=negative,totals=totals,refusals=3,spectral=spectral_motif(),status="PASS")

if __name__=="__main__":print(campaign())

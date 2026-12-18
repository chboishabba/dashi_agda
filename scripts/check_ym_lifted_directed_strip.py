#!/usr/bin/env python3
"""Exact rational complex-strip bounds for the actual averaged flat first/two shells.
Uses existing analytic real coercivity >=1/48; no quantum-vertex interval claim.
"""
from collections import defaultdict
from fractions import Fraction as Q
from check_ym_mixed_wave_generated import Lift

Z=(0,0,0,0)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def clean(r):return {k:v for k,v in r.items() if v}
def rows(lift):
    ch=lift.ch;free={int(e):i for i,e in enumerate(ch.free)};avg=[]
    for c in range(ch.C):
        a=defaultdict(Q)
        for j in range(16):
            for e,d in ((ch.l1[c,j],Z),(ch.l2[c,j],Z),(ch.r[c,j],tuple(lift.rshift[c,j]))):
                if int(e) in free:a[free[int(e)],d]+=Q(1,16)
        avg.append(clean(a))
    U=[];V=[]
    for e in range(ch.E):
        a=defaultdict(Q);b={};c=int(ch.cross[e])
        if e in free:a[free[e],Z]+=1
        if c<ch.C:
            for k,v in avg[c].items():a[k]-=v
            b[c,Z]=Q(1)
        U.append(clean(a));V.append(b)
    def curl(src):
        out=[]
        for f,sh in zip(ch.faces,lift.fshift):
            a=defaultdict(Q)
            for e,d,s in zip(f,sh,(1,1,-1,-1)):
                for (i,r),v in src[e].items():a[i,add(tuple(d),r)]+=s*v
            out.append(clean(a))
        return out
    return U,V,curl(U),curl(V)
def coeff(r):return {(i,j,d):v for i,a in enumerate(r) for (j,d),v in a.items()}
def gram(A,B):
    out=defaultdict(Q)
    for a,b in zip(A,B):
        for (i,r),v in a.items():
            for (j,s),w in b.items():out[i,j,sub(s,r)]+=v*w
    return clean(out)
def bounds(C):
    r=defaultdict(Q);c=defaultdict(Q);rm=defaultdict(Q);cm=defaultdict(Q);D=0
    for (i,j,d),v in C.items():
        n=sum(map(abs,d));D=max(D,n);r[i]+=abs(v);c[j]+=abs(v);rm[i]+=n*abs(v);cm[j]+=n*abs(v)
    return max((*r.values(),*c.values())),max((*rm.values(),*cm.values())),D

def run():
    U,V,A,B=rows(Lift(1));H=gram(A,A);assert all(H[j,i,tuple(-x for x in d)]==v for (i,j,d),v in H.items())
    lam=Q(1,48);h,m,d=bounds(H);s=min(Q(1,2*d),lam/(4*m));assert 2*s*m<=lam/2
    # On this strip, exp(s*D)<=2 if s*D<=1/2; actual A/B/U/V supports also covered.
    for X in (A,B,U,V):assert s*bounds(coeff(X))[2]<=Q(1,2)
    a=2*bounds(coeff(A))[0];b=2*bounds(coeff(B))[0];u=2*bounds(coeff(U))[0];v=2*bounds(coeff(V))[0]
    g=2/lam;K=b*b+b*a*g*a*b
    # The unitary alias transform for real k acquires a diagonal factor exp(-Im k.x/2).
    # ||E(z)|| ||E(-z)^T|| <= exp(4*s) <= 2.
    assert 4*s<=Q(1,2);Ksup=2*K
    Hsup=u*u*Ksup
    # Cauchy on polydisc radius s/2 in inner half-strip, then move 4 coordinates.
    s2=min(s/2,lam*s/(16*Hsup));assert 8*s2*Hsup/s<=lam/2
    print('H Laurent terms',len(H),'norm',h,'moment',m,'support',d,flush=True)
    print('A B U V upper bounds',a,b,u,v,flush=True)
    print('first strip',s,float(s),'inverse upper',g,flush=True)
    print('K1 strip upper',K,'aliased upper',Ksup,'H2 strip upper',Hsup,flush=True)
    print('second strip',s2,float(s2),'inverse upper',g,flush=True)
    print('PASS exact rational reference strip; no loop or interacting certificate',flush=True)
if __name__=='__main__':run()

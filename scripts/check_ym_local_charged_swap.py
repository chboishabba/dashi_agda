#!/usr/bin/env python3
"""Exact local replica swap, energy witness, and conditional variance controls."""
from fractions import Fraction as Q
from itertools import product


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)


def inv(a): return (a[0],-a[1],-a[2],-a[3])
def norm2(a): return sum(x*x for x in a)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
G=tuple(tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (1,-1))
I=G[0]


def run():
    checks=0
    # Triangle with oriented tree edges 0->1, 1->2 and chord 2->0.
    # Gauge alignment g0=1,g1=u,g2=uv; chord becomes uvw.
    for u,v,w in product(G,repeat=3):
        g1=u;g2=mul(u,v); c=mul(g2,w)
        assert mul(mul(I,u),inv(g1))==I;checks+=1
        assert mul(mul(g1,v),inv(g2))==I;checks+=1
        assert mul(inv(g2),c)==w;checks+=1
        for cp in G:
            wp=mul(inv(g2),cp)
            assert mul(mul(u,v),wp)==cp;checks+=1
            assert norm2(sub(w,wp))==norm2(sub(c,cp));checks+=1
    # Two independent copies of an actual noncommuting finite loop model.
    # Exterior field couples to the chord and is NOT swapped.
    E=lambda u,v: 1-mul(u,inv(v))[0]
    for h,k in product(G,repeat=2):
        weights={(x,y):Q(2)**(-E(x,h)-E(y,k)) for x,y in product(G,repeat=2)}
        Z=sum(weights.values());weights={xy:w/Z for xy,w in weights.items()}
        F=lambda x:Q(x[0])+2*Q(x[1])
        m=sum(w*(F(x)-F(y)) for (x,y),w in weights.items())
        variance=sum(w*(F(x)-F(y)-m)**2 for (x,y),w in weights.items())
        seen=set(); cond=Q(0); exact=Q(0)
        for x,y in weights:
            if (x,y) in seen:continue
            seen.update(((x,y),(y,x)))
            w=weights[x,y];v=weights[y,x]
            if x==y:continue
            p=w/(w+v);d=F(x)-F(y)
            attenuation=4*p*(1-p)
            assert attenuation==1-((w-v)/(w+v))**2;checks+=1
            cond+=(w+v)*attenuation*d*d
            exact+=w*attenuation*d*d+v*attenuation*d*d
        assert cond==exact;checks+=1
        assert cond<=variance;checks+=1
    # Exact plaquette chord energy difference identity, and squared bound.
    for P,Qp in product(G,repeat=2):
        A=sub(P,I);B=sub(Qp,P);dot=sum(a*b for a,b in zip(A,B))
        diff=(1-Qp[0])-(1-P[0])
        assert diff==dot+norm2(B)/Q(2);checks+=1
        assert dot*dot<=norm2(A)*norm2(B);checks+=1
        assert abs(diff)<=norm2(A)/Q(2)+norm2(B);checks+=1
    # Finite positive two-state reversible transfer: two-sided conditioning
    # only decreases E Var(F(X)|Y), and I-P² <= 2(I-P).
    for r in (Q(1,8),Q(1,4),Q(3,8)):
        P=((1-r,r),(r,1-r));F=(Q(-2),Q(3))
        mean=sum(F)/2;var=sum((v-mean)**2 for v in F)/2
        d=sum(P[i][j]*(F[i]-F[j])**2 for i,j in product(range(2),repeat=2))/4
        one=Q(0);two=Q(0)
        for y in range(2):
            m=sum(P[y][x]*F[x] for x in range(2))
            one+=sum(P[y][x]*(F[x]-m)**2 for x in range(2))/2
            for z in range(2):
                w=[P[y][x]*P[x][z] for x in range(2)];s=sum(w)
                m=sum(w[x]*F[x] for x in range(2))/s
                two+=sum(w[x]*(F[x]-m)**2 for x in range(2))/2
        assert two<=one<=2*d;checks+=1
        assert one==var*(1-(1-2*r)**2);checks+=1
    print(f'{checks} exact assertions PASS')

if __name__=='__main__':run()

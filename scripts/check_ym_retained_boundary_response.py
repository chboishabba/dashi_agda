"""TG92: exact finite-law tests; not a Wilson integration or mass gap."""
from fractions import Fraction as F
from itertools import product
from random import Random

# Dual numbers: value and exact first derivative.
class J:
    def __init__(self, v=0, d=0): self.v, self.d = F(v), F(d)
    def __add__(a,b):
        if not isinstance(b,J): b=J(b)
        return J(a.v+b.v,a.d+b.d)
    __radd__=__add__
    def __neg__(a): return J(-a.v,-a.d)
    def __sub__(a,b): return a+-b
    def __mul__(a,b):
        if not isinstance(b,J): b=J(b)
        return J(a.v*b.v,a.d*b.v+a.v*b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,J): b=J(b)
        return J(a.v/b.v,(a.d*b.v-a.v*b.d)/b.v**2)


def main():
    rng=Random(9201); count=0; failures_of_omission=0
    states=list(product(range(2),repeat=3)) # Q=q, B=x, other cube=y
    for trial in range(160):
        # Original factorization of cubes conditional on retained q.
        k=[rng.randrange(1,8) for _ in range(2)]
        a=[[rng.randrange(1,8) for _ in range(2)] for _ in range(2)]
        b=[[rng.randrange(1,8) for _ in range(2)] for _ in range(2)]
        sq=[rng.randrange(8) for _ in range(2)]
        sx=[[rng.randrange(8) for _ in range(2)] for _ in range(2)]
        sy=[[rng.randrange(8) for _ in range(2)] for _ in range(2)]
        s=[sq[q]+sx[q][x]+sy[q][y] for q,x,y in states]
        raw=[J(k[q]*a[q][x]*b[q][y],-k[q]*a[q][x]*b[q][y]*s[i]) for i,(q,x,y) in enumerate(states)]
        p=[v/sum(raw) for v in raw]
        Q=[q for q,x,y in states]; B=[x for q,x,y in states]; R=[(q,x) for q,x,y in states]
        def cond(vals,labels):
            return [sum(p[j]*vals[j] for j in range(8) if labels[j]==lab)/sum(p[j] for j in range(8) if labels[j]==lab) for lab in labels]
        def mean(vals): return sum(p[i]*vals[i] for i in range(8))
        SQ=cond(s,Q); SR=cond(s,R); SB=cond(s,B)
        sxv=[sx[q][x] for q,x,y in states]; syv=[sy[q][y] for q,x,y in states]
        dx=cond(sxv,R); ax=cond(sxv,Q); dy=cond(syv,R); ay=cond(syv,Q)
        for i in range(8):
            assert dy[i].v==ay[i].v
            assert SR[i].v-SQ[i].v==dx[i].v-ax[i].v
            count+=2
        marks=[[J(rng.randrange(-5,6),rng.randrange(-3,4)) for _ in states] for _ in range(2)]
        W=[cond(mark,Q) for mark in marks]; X=[cond(w,B) for w in W]
        norms=[mean([z*z for z in x]) for x in X]; E,D=norms; N=E+D
        if N.v==0: continue
        r=E/N; coeff=[1-r.v,-r.v]
        score=[SR[i].v-SB[i].v/2 for i in range(8)]
        full=sum(p[i].v*coeff[c]*X[c][i].v*(W[c][i].d-W[c][i].v*score[i]) for c in range(2) for i in range(8))
        omitted=sum(p[i].v*coeff[c]*X[c][i].v*(W[c][i].d-W[c][i].v*(SQ[i].v-SB[i].v/2)) for c in range(2) for i in range(8))
        assert full==N.v*r.d/2; count+=1
        failures_of_omission+=int(omitted!=full)
        for c in range(2):
            A=marks[c]; AW=cond([A[i].v*s[i] for i in range(8)],Q); Ad=cond([z.d for z in A],Q)
            for i in range(8):
                assert W[c][i].d==Ad[i].v-AW[i].v+W[c][i].v*SQ[i].v; count+=1
    # Norm-vector angle bound: squared perpendicular distance <= squared error.
    for x,y,u,v in product(range(6),repeat=4):
        if x*x+y*y==0 or u*u+v*v==0: continue
        assert (x*v-y*u)**2 <= ((x-u)**2+(y-v)**2)*(u*u+v*v)
        count+=1
    assert failures_of_omission>0
    print(f'{count} exact controls PASS; omission of boundary correction fails in {failures_of_omission} fixtures')

if __name__=='__main__': main()

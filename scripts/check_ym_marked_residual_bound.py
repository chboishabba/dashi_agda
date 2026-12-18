"""Exact noncommuting rectangular P.88 bubble error controls."""
from fractions import Fraction as Q
from random import Random
import sympy as S
from ym_marked_residual_bound import IDX,ZERO,marked_bubble_bound


def mul(a,b,op):
    out={}
    for (p,l),x in a.items():
        for (q,m),y in b.items():
            i=p+q,l+m
            if i not in IDX:continue
            v=op(x,y);out[i]=out[i]+v if i in out else v
    return out


def add(a,b,s=1):return {i:a[i]+s*b[i] for i in IDX}
def dot(a,b):return mul(a,b,lambda x,y:S.trace(x.T*y))
def act(L,X,R):return mul(mul(L,X,lambda x,y:x*y),R,lambda x,y:x*y)


def inverse(a):
    z=a[ZERO].inv();out={ZERO:z}
    for i in sorted(IDX,key=sum)[1:]:
        p,l=i;r=S.zeros(z.rows)
        for j in IDX:
            if j!=ZERO and (p-j[0],l-j[1]) in out:
                r+=a[j]*out[p-j[0],l-j[1]]
        out[i]=-z*r
    return out


def cap(a):return Q(max(sum(abs(x) for x in a.row(i)) for i in range(a.rows)))
def l1(a):return Q(sum(abs(x) for x in a))


def main():
    rng=Random(369);count=0
    for _ in range(24):
        def mat(n,m):return S.Matrix(n,m,[S.Rational(rng.randint(-2,2),5) for _ in range(n*m)])
        def h(n):
            a={i:mat(n,n) for i in IDX};a={i:(v+v.T)/2 for i,v in a.items()};a[ZERO]=S.eye(n);return a
        L,R=h(2),h(3);B={i:mat(2,3) for i in IDX};X={i:mat(2,3) for i in IDX}
        truth=act(inverse(L),B,inverse(R))
        for exact_first in (False,True):
            if exact_first:
                for i in (ZERO,(1,0),(0,1)):X[i]=truth[i]
            AX=act(L,X,R);r=add(B,AX,-1)
            objective=add({i:2*v for i,v in dot(B,X).items()},dot(X,AX),-1)
            error=add(dot(B,truth),objective,-1)
            exact=dot(r,act(inverse(L),r,inverse(R)))
            caps=marked_bubble_bound({i:cap(L[i]) for i in IDX},{i:cap(R[i]) for i in IDX},{i:l1(r[i]) for i in IDX})
            for i in IDX:
                assert exact[i]==error[i];assert abs(error[i])<=caps[i];count+=2
            if exact_first:assert caps[2,1]==0 and error[2,1]==0;count+=1
    print(count,'exact rectangular marked residual checks PASS')

if __name__=='__main__':main()

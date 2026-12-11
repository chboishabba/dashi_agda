"""BA65-68: exact finite positive-kernel controls of blocked collar geometry.
Finite rational C3 analogues, not a continuous Wilson integration or mass gap.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def mm(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]


def ratio(a):
    return max(a[i][j]*a[k][l]/(a[i][l]*a[k][j])
               for i,k,j,l in product(range(len(a)),range(len(a)),range(len(a[0])),range(len(a[0]))))


def block_controls():
    n=0
    for seed in range(1,9):
        k=[Q(seed+3),Q(1),Q(2)];k=[x/sum(k) for x in k]
        for m in range(1,6):
            p=eye(3);u=eye(3);lo=Q(1);hi=Q(1);shift=0
            for t in range(m):
                d=(seed+t*t)%3;shift=(shift+d)%3
                a=[[k[(j-i-d)%3] for j in range(3)] for i in range(3)]
                v=[Q(1+((i+seed+3*t)%5),5) for i in range(3)]
                lo*=min(v);hi*=max(v)
                p=mm(p,[[a[i][j]*v[j] for j in range(3)] for i in range(3)])
                u=mm(u,a)
            un=eye(3)
            for t in range(m):un=mm(un,[[k[(j-i)%3] for j in range(3)]for i in range(3)])
            for i,j in product(range(3),repeat=2):
                assert u[i][j]==un[i][(j-shift)%3];n+=1
                assert lo*u[i][j]<=p[i][j]<=hi*u[i][j];n+=1
            assert ratio(p)<= (max(map(max,p))/min(map(min,p)))**2;n+=1
            # Arbitrary endpoint weights do not increase the projective diameter.
            l=[[Q(1+(i+2*j+seed)%7) for j in range(3)] for i in range(2)]
            r=[[Q(1+(3*i+j+seed)%7) for j in range(2)] for i in range(3)]
            assert ratio(mm(mm(l,p),r))<=ratio(p);n+=1
    return n


def normalize(p):
    z=sum(p.values());return {x:v/z for x,v in p.items()}


def marginal(p,ix):
    out={}
    for x,v in p.items():
        k=tuple(x[i] for i in ix);out[k]=out.get(k,Q(0))+v
    return out


def collar_controls():
    n=0;states=list(product(range(2),repeat=3))
    for seed in range(1,9):
        for depth in (1,2,4,8):
            # Two actual positive bridges from the far gap to (other gap,pinned slice).
            B=[[Q(seed+2),Q(1)],[Q(1),Q(seed+2)]];P=eye(2)
            for _ in range(depth):P=mm(P,B)
            for x,y,z in states:
                assert P[x][y]>0 and P[x][z]>0;n+=1
            p=normalize({(x,y,z):P[x][y]*P[x][z]*Q(1+seed*x)*Q(1+y+2*z+seed*y*z) for x,y,z in states})
            px=marginal(p,(0,));pyz=marginal(p,(1,2));D=ratio(P)**2
            for x,y,z in states:
                r=p[x,y,z]/(px[x,]*pyz[y,z]);assert 1/D<=r<=D;n+=1
            # The pinned score lives entirely on the other side of the cut.
            # Test full signed tangent against nonseparable gap tests by finite differences algebra.
            for A in ({v:Q(v[1]+2*v[2]) for v in states},{v:Q(3*v[1]*v[2]-v[2]) for v in states}):
                b=sum(p[v]*A[v] for v in states);Bmax=max(map(abs,A.values()))
                dp={v:p[v]*(A[v]-b) for v in states}
                j=marginal(p,(0,1));u=marginal(p,(0,));v=marginal(p,(1,))
                dj=marginal(dp,(0,1));du=marginal(dp,(0,));dv=marginal(dp,(1,))
                defect={k:dj[k]-du[k[:1]]*v[k[1:]]-u[k[:1]]*dv[k[1:]] for k in j}
                # Swap the far gap while retaining the score on the other side.
                # General product comparison: derivative bound <= 8 B ||joint-product||_1.
                err=sum(abs(w-px[x,]*pyz[y,z]) for (x,y,z),w in p.items())
                assert sum(map(abs,defect.values()))<=8*Bmax*err;n+=1
                for mask in range(16):
                    h=lambda x,y:Q(1 if mask>>(2*x+y)&1 else -1)
                    want=sum(h(*k)*w for k,w in defect.items())
                    got=Q(0)
                    for a,c,d in product(states,repeat=3):
                        h00=h(a[0],a[1]);h10=h(c[0],a[1]);h20=h(d[0],a[1]);
                        got+=p[a]*p[c]*p[d]*((h00-h10)*(A[a]-b)-(h10-h20)*A[c])
                    assert want==got;n+=1
    return n


def exponent_controls():
    n=0
    # Rational exponents for the common b=beta^(1/40), s*=sqrt(beta), m=beta^(1/4).
    assert Q(10,40)+1-Q(1,2)==Q(3,4);n+=1
    assert Q(3,40)+1-Q(1,4)==Q(33,40);n+=1
    assert Q(3,40)+Q(1,2)+Q(1,4)==Q(33,40);n+=1
    assert Q(33,40)<1;n+=1
    # The same matching pressure counts apply with zero, intermediate, and full spatial weights.
    for T in (4,6,10,16):
        for sides in ((4,4,4),(4,6,10),(6,8,12)):
            V0=prod(sides);V=T*V0;rank=3*V+1;peel=3*(T-1)*V0
            assert rank-peel==3*V0+1 and rank-peel<=4*V0;n+=1
            for s in (Q(0),Q(1,8),Q(1,2),Q(1)):
                # Fourfold reflection weight at t=1/8 removes at most half each literal coupling.
                for w in (Q(1),s):assert w-4*Q(1,8)*w==w/2;n+=1
    return n


if __name__=='__main__':
    a=block_controls();b=collar_controls();c=exponent_controls()
    print('blocked rotation and endpoint comparisons',a)
    print('two-bridge conditional and signed tangent comparisons',b)
    print('pressure rank, weighted dissemination and scaling',c)
    print('PASS',a+b+c,'exact rational assertions; finite analogues only')

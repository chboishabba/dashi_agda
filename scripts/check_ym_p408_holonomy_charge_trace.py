#!/usr/bin/env python3
"""Exact Z2 one-spatial-square control of fixed-holonomy charged traces.
Not a four-dimensional or continuum Wilson calculation.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as s


def compute(r, m):
    r=s.Rational(r.numerator,r.denominator)
    J=s.Matrix([[0,1],[1,0]])
    V=s.eye(2)+r*J
    z=[]; d=[]
    for k in range(3):
        T=s.diag(r**k,r**(4-k))*V
        z.append(s.trace(T**m))
        d.append(s.trace(J*T*J*T**(m-1)-J*T**2*J*T**(m-2)))
    # Dual characters indexed by subsets of four edges modulo full cycle.
    reps=range(8)
    twists=[h for h in range(16) if h.bit_count()%2==0]
    Z={h:sum((-1)**((h&j).bit_count()%2)*z[j.bit_count() if j.bit_count()<=2 else 1] for j in reps) for h in twists}
    D={h:sum((-1)**((h&j).bit_count()%2)*d[j.bit_count() if j.bit_count()<=2 else 1] for j in reps) for h in twists}
    # Independent direct full 16-state transfer in link coordinates.
    w=(1+r)/(1-r)
    C=s.Matrix(16,16,lambda a,b:w**(4-(int(a)^int(b)).bit_count())/(w+1)**4)
    W=s.diag(*[1+r*(-1)**j.bit_count() for j in range(16)])
    F=s.diag(*[(-1)**j.bit_count() for j in range(16)])
    T=C*W
    A=T**m; B=F*T*F*T**(m-1)-F*T**2*F*T**(m-2)
    for h in twists:
        assert Z[h]==sum(A[j^h,j] for j in range(16))
        assert D[h]==sum(B[j^h,j] for j in range(16))
        assert Z[h]>0
    for j in reps:
        k=min(j.bit_count(),4-j.bit_count())
        assert sum((-1)**((h&j).bit_count()%2)*Z[h] for h in twists)/8==z[k]
        assert sum((-1)**((h&j).bit_count()%2)*D[h] for h in twists)/8==d[k]
        assert d[k]>=0
    assert sum(D.values())/sum(Z.values())==d[0]/z[0]
    assert sum((D[h]-d[0])**2 for h in twists)/8==sum(d[min(j.bit_count(),4-j.bit_count())]**2 for j in range(1,8))
    return z,d,Z,D


def main():
    cases=[(Q(1,3),6),(Q(2,3),4)]
    results=[]
    for r,m in cases:
        z,d,Z,D=compute(r,m)
        physical=d[0]/z[0]; fixed=D[0]/Z[0]
        results.append((physical,fixed))
        print('r=',r,'period=',m,'physical=',physical,'identity twist=',fixed,'charged sector=',d[1]/z[1])
    assert results[0][1]>results[0][0]
    assert results[1][1]<results[1][0]
    print('102 exact assertions passed (two complete finite square cases)')
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--plot');args=p.parse_args()
    if args.plot:
        import matplotlib
        matplotlib.use('Agg')
        import matplotlib.pyplot as plt
        fig,ax=plt.subplots(figsize=(9,5),layout='constrained')
        x=[0,1]; ax.bar([v-.18 for v in x],[float(v[0]) for v in results],.36,label='Original gauge-projected decrement');ax.bar([v+.18 for v in x],[float(v[1]) for v in results],.36,label='Fixed identity holonomy')
        ax.set_xticks(x,['Isotropic r=1/3\n6 time slices','Isotropic r=2/3\n4 time slices']);ax.set_ylabel('Normalized plaquette decrement');ax.set_title('Fixing trivial holonomy does not preserve the physical decrement');ax.legend();ax.grid(axis='y',alpha=.2);ax.text(.5,-.22,'Exact Z2 one-square controls, not 4D continuum Yang–Mills data.',transform=ax.transAxes,ha='center');fig.savefig(args.plot,dpi=150)

if __name__=='__main__':main()

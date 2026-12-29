from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter
from math import sin, cos, pi


def points(n,d): return product(range(n),repeat=d)
def shift(x,i,t,n): return tuple((v+(t if j==i else 0))%n for j,v in enumerate(x))
def base(x,y,L): return tuple(L*u+v for u,v in zip(x,y))
def curl(A,n,d):
    return {(x,i,j):A[x,i]+A[shift(x,i,1,n),j]-A[shift(x,j,1,n),i]-A[x,j]
            for x in points(n,d) for i,j in combinations(range(d),2)}

# Unnormalized sums on 1- and 2-cochains, with common L^d start normalization.
def avg(A,n,d,L,k):
    M=n//L; out={}
    for x in points(M,d):
        for axes in combinations(range(d),k):
            acc=0
            for y in points(L,d):
                for ts in product(range(L),repeat=k):
                    z=base(x,y,L)
                    for i,t in zip(axes,ts): z=shift(z,i,t,n)
                    acc+=A[(z,)+axes]
            out[(x,)+axes]=Q(acc,L**d)
    return out


def run():
    counts=Counter()
    for d,L,M in [(2,2,2),(3,2,2),(4,2,2),(4,3,2),(4,4,2)]:
        n=L*M
        A={(x,i): ((sum((j+2)*v for j,v in enumerate(x))*(i+3)+sum(x)**2+3*i)%13)-6 for x in points(n,d) for i in range(d)}
        F=curl(A,n,d); a=avg(A,n,d,L,1); f=avg(F,n,d,L,2); direct=curl(a,M,d)
        for k in f:
            assert f[k]==direct[k]; counts['cochain commute']+=1
        # General d scaling L^(4-d) times fine norm, equivalent in d=4.
        assert sum(v*v for v in f.values())<=Q(L**4,L**d)*sum(v*v for v in F.values()); counts['energy Jensen']+=1
        # Exact incidence multiplicity for plaquette averages, no wraps lost.
        hits=Counter()
        for x in points(M,d):
            for y in points(L,d):
                for t,s in product(range(L),repeat=2):
                    z=shift(shift(base(x,y,L),0,t,n),1,s,n); hits[z]+=1
        assert len(hits)==n**d and set(hits.values())=={L**2}; counts['face ownership']+=len(hits)
        # Literal thin path extension, one prescribed integer coarse link per path.
        W={(x,i):((sum((j+1)*v for j,v in enumerate(x))+3*i)%7)-3 for x in points(M,d) for i in range(d)}
        ext={(x,i):Q(0) for x in points(n,d) for i in range(d)}; owned=set()
        for (x,i),v in W.items():
            z=tuple(L*u for u in x)
            path=[(shift(z,i,t,n),i) for t in range(L)]
            assert len(set(path))==L and not owned.intersection(path); owned.update(path); counts['disjoint path']+=1
            for k in path: ext[k]=Q(v,L)
            assert sum(ext[k] for k in path)==v; counts['thin right inverse']+=1
            for (u,a,b) in ((u,a,b) for u in [z] for a,b in combinations(range(d),2)):
                # A plaquette never contains two links of one collinear path.
                face={(u,a),(shift(u,a,1,n),b),(shift(u,b,1,n),a),(u,b)}
                assert len(face.intersection(path))<=1; counts['path independence sample']+=1
        assert sum(v*v for v in ext.values())==Q(sum(v*v for v in W.values()),L); counts['thin norm']+=1
        assert sum(v*v for v in curl(ext,n,d).values())<=Q(8*(d-1),L)*sum(v*v for v in W.values()); counts['thin energy']+=1
    for d in (2,3,4):
        n=8; L=4
        A={(x,i): (sum((j+1)*v for j,v in enumerate(x))+3*i)%11 for x in points(n,d) for i in range(d)}
        for k,field in [(1,A),(2,curl(A,n,d))]:
            direct=avg(field,n,d,L,k); nested=avg(avg(field,n,d,2,k),n//2,d,2,k)
            for key in direct: assert direct[key]==nested[key]; counts['nested average']+=1
    # Exact rational SU2 normalized-character recurrence at rational x.
    # Prove uniform inequality via adjacent pairing; test 101 x values, 64 irreps.
    for t in range(-50,51):
        x=Q(t,50); u0,u1=Q(1),2*x
        for n in range(1,65):
            assert abs(u1)/(n+1)<=1-Q(1,3)*(1-x*x); counts['character bound']+=1
            u0,u1=u1,2*x*u1-u0
    # Floating comparator only: spectral prolongation factors bounded on real momenta.
    for L in (2,4,8,16):
        for p in (-pi,-1.1,0.,1.1,pi):
            h=1. if p==0 else abs(sin(p/2)/(L*sin(p/(2*L))))
            assert h+1e-14>=2/pi; counts['Fourier factor numerical']+=1
    for k,v in sorted(counts.items()): print(k,v,'PASS')
    exact=sum(v for k,v in counts.items() if k!='Fourier factor numerical')
    print('EXACT TOTAL',exact,'PASS; floating comparator',counts['Fourier factor numerical'])

if __name__=='__main__': run()

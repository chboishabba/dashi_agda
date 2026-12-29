"""DASHI finite saturation diagnostic; classical connecting map, CP093-P2 motivation."""
from itertools import product
from math import gcd
from sympy import Matrix, diag
from sympy.matrices.normalforms import hermite_normal_form

def check():
    maps=marks=0
    for p in (2,3,5):
        for a,b in product((p,p*p),repeat=2):
            H=list(product(range(a),range(b)))
            for d in (p,p*p):
                for u,v in product(range(d),repeat=2):
                    if (a*u)%d or (b*v)%d: continue
                    f=lambda x:(u*x[0]+v*x[1])%d
                    K=[x for x in H if f(x)==0]
                    for c in (p,p*p):
                        mul=lambda x:((c*x[0])%a,(c*x[1])%b)
                        cK={mul(x) for x in K}
                        fibers={}
                        for x in H: fibers.setdefault(f(x),[]).append(x)
                        for y,F in fibers.items():
                            if c*y%d: continue
                            good=any(mul(x)==(0,0) for x in F)
                            assert all((mul(x) in cK)==good for x in F)
                            # Independent lattice membership for cK.
                            L=Matrix([[a,0]+[x[0] for x in cK],[0,b]+[x[1] for x in cK]])
                            B=hermite_normal_form(L)
                            assert all(t.q==1 for t in B.inv()*Matrix(mul(F[0])))==good
                            marks+=1
                        maps+=1
    for p in (2,3,5,7):
        H=list(product(range(p*p),range(p)))
        T=[(x,y) for x,y in H if (p*x)%(p*p)==0]
        f=lambda x,y:((x+y)%p,y)
        assert any(f(*x)==(1,0) for x in H)
        assert any(f(*x)[0]==1 for x in T) and any(f(*x)[1]==0 for x in T)
        assert all(f(*x)!=(1,0) for x in T)
    print(f'PASS {maps} map/precision combinations; {marks} marked fibres; 4 joint path controls')
if __name__=='__main__': check()

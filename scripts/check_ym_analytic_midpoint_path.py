"""TG93 exact controls; no continuum Wilson or physical-gap certificate."""
from itertools import product
import sympy as s


def main():
    t=s.symbols('t', real=True)
    count=0
    # Common analytic zeros: squared norm ratio, normalized signed response,
    # and positive dyadic band truncations have removable singularities.
    for m, a, b, c, d in product(range(1,5),range(1,4),range(1,4),range(-1,2),range(-1,2)):
        u=a+c*t; v=b+d*t
        n=u*u+v*v; e=u*u
        U=t**m*u; V=t**m*v
        N=U*U+V*V; E=U*U
        assert s.expand(E*n-e*N)==0; count+=1
        # N*E'-E*N' loses the radial term exactly.
        assert s.expand(N*s.diff(E,t)-E*s.diff(N,t)-t**(4*m)*(n*s.diff(e,t)-e*s.diff(n,t)))==0; count+=1
        # For unequal vanishing orders the continued ratio reaches 0 or 1.
        E2=t**(2*m+2)*u*u; D2=t**(2*m)*v*v
        assert s.limit(s.cancel(E2/(E2+D2)),t,0)==0; count+=1
    # Positive, injective finite symmetric transfer, nonconstant multiplication;
    # compare direct BC5 kernels with the double commutator before padding.
    for a,b,c,d in product(range(2,5),range(1,3),range(1,4),range(1,4)):
        K=s.Matrix([[a+b,b],[b,a+1]])
        assert K.det()>0 and K[0,0]>0; count+=1
        H=s.diag(c,c+d)
        for k,p,q in [(2,0,0),(2,1,2),(4,0,1)]:
            L=K**k; J=H*L-L*H; R=L*L*H+H*L*L-2*L*H*L
            assert R==J*L-L*J; count+=1
            E=K**p*R*K**q; D=K**(p+k//2)*J*K**(q+k//2)
            assert sum(x*x for x in E)>0 and sum(x*x for x in D)>0; count+=1
    # Two-dimensional slice-mark family modulo constants: exact Gram margin.
    for a,b,c in product(range(2,5),range(1,3),range(1,3)):
        K=s.Matrix([[a+4,b,c],[b,a+3,1],[c,1,a+2]])
        assert K.is_positive_definite; count+=1
        L=K**2
        hs=[s.diag(1,0,0),s.diag(0,1,0)]
        js=[H*L-L*H for H in hs]; rs=[J*L-L*J for J in js]
        es=[K*R*K for R in rs]; ds=[K**2*J*K**2 for J in js]
        def gram(xs): return s.Matrix([[s.trace(A.T*B) for B in xs] for A in xs])
        GE,GD=gram(es),gram(ds)
        assert GE[0,0]>0 and GE.det()>0; count+=1
        assert GD[0,0]>0 and GD.det()>0; count+=1
        # det(GE)/tr(GE) <= lambda_min(GE), tr(GD) >= lambda_max(GD).
        delta=GE.det()/(s.trace(GE)*s.trace(GD))
        M=GE-delta*GD
        assert delta>0 and M[0,0]>=0 and M[1,1]>=0 and M.det()>=0; count+=1
    # Strict finite-cutoff midpoint positivity does not give a common margin.
    # Symmetric positive 2-state transfer with eigenvalues 1 and 1-eps.
    for k in range(2,25):
        eps=s.Rational(1,2**k); K=s.Matrix([[1-eps/2,eps/2],[eps/2,1-eps/2]])
        H=s.diag(1,-1); L=K**2; J=H*L-L*H; R=L*L*H+H*L*L-2*L*H*L
        D=K*J*K; E=R
        ratio=sum(x*x for x in E)/sum(x*x for x in D)
        assert ratio==((1-(1-eps)**2)/(1-eps))**2; count+=1
        assert 0<ratio<16*eps**2; count+=1
    print(f'{count} exact symbolic/rational controls PASS')

if __name__=='__main__': main()

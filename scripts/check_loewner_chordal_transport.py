"""JMD/DASHI: exact chordal source normalization and centered residues.
Theodosiadis DOI 10.1007/s40315-024-00567-y, §4, prior art.
Symbolic algebra checks, not a conformal mapping kernel proof.
"""
import sympy as S

z,u=S.symbols('z u')


def source(drivers):
    Q=S.prod(z-k for k,b in drivers)
    P=S.expand(z*Q+sum(4*b*S.prod(z-l for l,c in drivers if l!=k) for k,b in drivers))
    assert S.cancel(P/Q-z-sum(4*b/(z-k) for k,b in drivers))==0
    return S.Poly(P,z),S.Poly(Q,z)


def residues(P,Q):
    roots=S.roots(P.as_expr(),z)
    assert sum(roots.values())==P.degree()
    out={}
    for r,m in roots.items():
        divisor=S.Poly((z-r)**m,z,extension=True)
        # Build cofactor via roots, avoiding floating or ambiguous division.
        other=S.prod((z-s)**n for s,n in roots.items() if s!=r)
        G=Q.as_expr()/other
        out[r]=tuple(S.simplify(S.diff(G,z,m-j).subs(z,r)/S.factorial(m-j)) for j in range(1,m+1))
    part=sum(a/(z-r)**j for r,cs in out.items() for j,a in enumerate(cs,1))
    assert S.cancel(part-Q.as_expr()/P.as_expr(),extension=True)==0
    assert S.simplify(sum(cs[0] for cs in out.values())-1)==0
    return out


def primitive(rows):
    return sum(cs[0]*S.log(z-r)-sum(a/((j-1)*(z-r)**(j-1)) for j,a in enumerate(cs,1) if j>1) for r,cs in rows.items())


def check(drivers,kind):
    P,Q=source(drivers);R=residues(P,Q);K=primitive(R);F=P.as_expr()/Q.as_expr()
    assert S.cancel(S.diff(K,z)*F-1,extension=True)==0
    multiple=[r for r,cs in R.items() if len(cs)>1]
    if kind=='complex':
        beta=next(r for r in R if S.im(r)>0);B=R[beta][0]
        assert S.simplify(S.re(B))>0
        assert S.cancel(S.diff(K,z)/B-Q.as_expr()/(B*P.as_expr()),extension=True)==0
        # Residue at beta exactly one in the logarithmic derivative of exp(K/B).
        assert S.simplify(R[beta][0]/B)==1
    elif kind=='simple':
        assert all(r.is_real and len(cs)==1 for r,cs in R.items())
        rho,=tuple(r for r,cs in R.items() if cs[0]>0);B=R[rho][0]
        assert B>=1 and all(cs[0]<0 for r,cs in R.items() if r!=rho)
        assert S.cancel(-S.diff(K,z)/B+Q.as_expr()/(B*P.as_expr()),extension=True)==0
    else:
        rho,=multiple;cs=R[rho];assert len(cs)=={'double':2,'triple':3}[kind]
        others={r:a[0] for r,a in R.items() if r!=rho}
        assert all(a<0 for a in others.values())
        if kind=='triple':assert cs[2]<0
        # T(z)=1/(rho-z). Centered primitive is valid also at rho=0.
        transformed=sum(a/(u-1/(rho-r)) for r,a in others.items())-1/u+cs[1]
        if kind=='triple':transformed-=cs[2]*u
        actual=S.diff(K,z).subs(z,rho-1/u)/u**2
        assert S.cancel(actual-transformed,extension=True)==0
        if kind=='triple':
            literal=K-cs[2]/(2*(z-rho)**2)
            assert S.cancel(S.diff(literal-K,z)-cs[2]/(z-rho)**3)==0
        # At the source pole k, K'=0 and K''=1/(4b), independent of root regime.
    for k,b in drivers:
        ratio=S.cancel(Q.as_expr()/P.as_expr())
        assert ratio.subs(z,k)==0 and S.simplify(S.diff(ratio,z).subs(z,k)-1/(4*b))==0
    return P.as_expr(),R


def main():
    q=S.Rational
    fixtures=[([(3,q(1))],'complex'), ([(5,q(1))],'simple'), ([(4,q(1))],'double'),
              ([(-1,q(1,6)),(2,q(1,3))],'double'),
              ([(-2,q(1,2)),(2,q(1,2))],'triple'),
              ([(-1,q(2,5)),(4,q(27,20))],'triple')]
    for D,k in fixtures:
        p,R=check(D,k);print(k,p,R,flush=True)
    print('PASS 6 chordal normalization/residue fixtures; repeated zero and nonzero roots')
if __name__=='__main__':main()

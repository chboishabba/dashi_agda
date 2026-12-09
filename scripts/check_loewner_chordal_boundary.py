"""JMD/DASHI: original chordal real-root boundary fan certificate.
Classical global image geometry: Theodosiadis, DOI 10.1007/s40315-024-00567-y.
The symbolic checks exercise the algebraic producers, not a complex-analysis kernel.
"""
import sympy as S
from check_loewner_chordal_transport import source,residues,z


def boundary_certificate(drivers):
    P,Q=source(drivers);rows=residues(P,Q)
    assert all(r.is_real for r in rows)
    rs=sorted(rows);special=[r for r in rs if len(rows[r])>1 or rows[r][0]>0]
    assert len(special)==1
    rho=special[0];cs=rows[rho];m=len(cs)
    assert m in (1,2,3)
    assert all(len(rows[r])==1 and rows[r][0]<0 for r in rs if r!=rho)
    assert sum(c[0] for c in rows.values())==1
    if m==1:assert cs[0]>=1
    if m==2:assert cs[1]!=0
    if m==3:assert cs[2]<0
    # Im K(x+i0)/pi is constant in each root gap.
    def limit(r,side):
        if r in (-S.oo,S.oo):return 1
        a=rows[r]
        if len(a)==1:return -S.sign(a[0])
        if len(a)==2:return -S.sign(a[1])*side
        return -S.sign(a[2])
    gaps=[]
    for l,r in zip([-S.oo]+rs,rs+[S.oo]):
        ks=[k for k,b in drivers if l<k<r]
        assert len(ks)<=1
        height=sum(rows[p][0] for p in rs if p>=r)
        ends=(limit(l,1),limit(r,-1))
        if ks:
            assert ends==(1,1)
            k=ks[0];b=dict(drivers)[k]
            assert S.cancel(Q.as_expr()/P.as_expr()).subs(z,k)==0
            assert S.simplify(S.diff(Q.as_expr()/P.as_expr(),z).subs(z,k)-1/(4*b))==0
        else:assert ends in ((1,-1),(-1,1))
        gaps.append((l,r,height,tuple(ks),ends))
    assert len({g[2] for g in gaps})==len(gaps)
    empty=[g for g in gaps if not g[3]];slits=[g for g in gaps if g[3]]
    assert len(slits)==len(drivers) and len(empty)==3-m
    if m==1:
        lo,hi=sorted(g[2] for g in empty)
        assert hi-lo==cs[0] and all(lo<g[2]<hi for g in slits)
        domain=('strip',lo,hi)
    elif m==2:
        base=empty[0][2];side=S.sign(cs[1])
        assert all(side*(g[2]-base)>0 for g in slits)
        domain=('half-plane',base,side)
    else:domain=('plane',)
    # Test the common transformed derivative including the simple case.
    u=S.Symbol('u')
    transformed=sum(rows[r][0]/(u-1/(rho-r)) for r in rs if r!=rho)-1/u
    if m>=2:transformed+=cs[1]
    if m==3:transformed-=cs[2]*u
    assert S.cancel((Q.as_expr()/P.as_expr()).subs(z,rho-1/u)/u**2-transformed,extension=True)==0
    return domain,gaps


def complex_boundary_certificate(drivers):
    P,Q=source(drivers);rows=residues(P,Q)
    assert all(len(c)==1 for c in rows.values())
    beta,=tuple(r for r in rows if S.im(r)>0)
    B=rows[beta][0];assert S.simplify(rows[S.conjugate(beta)][0]-S.conjugate(B))==0
    rs=sorted(r for r in rows if r.is_real)
    assert len(rs)==len(drivers)-1 and all(rows[r][0]<0 for r in rs)
    A=S.simplify(S.re(B));assert A>=S.Rational(1,2)
    # Imaginary levels modulo pi, relative to the first gap.
    levels=[S.S.Zero]
    for r in rs:levels.append(S.simplify(levels[-1]-rows[r][0]))
    assert levels[-1]==2*A-1 and levels[-1]<2*A
    assert all(a<b for a,b in zip(levels,levels[1:]))
    gaps=[]
    for l,r,Y in zip([-S.oo]+rs,rs+[S.oo],levels):
        k,=tuple(k for k,b in drivers if l<k<r)
        b=dict(drivers)[k];Kp=S.cancel(Q.as_expr()/P.as_expr())
        assert Kp.subs(z,k)==0 and S.simplify(S.diff(Kp,z).subs(z,k)-1/(4*b))==0
        gaps.append((Y,k))
    # h=exp(K/B) extends at beta; its rotation per log radius is Im(1/B)/Re(1/B).
    lam=S.simplify(1/B)
    assert S.re(lam)>0
    twist=S.simplify(S.im(lam)/S.re(lam))
    assert S.simplify(twist+S.im(B)/A)==0
    return B,twist,gaps


def main():
    q=S.Rational
    fixtures=[([(5,q(1))],('strip',)), ([(4,q(1))],('half-plane',)),
              ([(-1,q(1,6)),(2,q(1,3))],('half-plane',)),
              ([(-2,q(1,2)),(2,q(1,2))],('plane',)),
              ([(-1,q(2,5)),(4,q(27,20))],('plane',)),
              ([(-4,q(1))],('half-plane',)),
              ([(-5,q(1))],('strip',))]
    for drivers,expected in fixtures:
        domain,gaps=boundary_certificate(drivers)
        assert domain[:1]==expected
        print(domain,[(g[2],g[3]) for g in gaps],flush=True)
    print('PASS 7 real-root boundary fans, common transformed derivative, signed half-plane orientations')
    for drivers in ([(3,q(1))],[(-2,q(1)),(2,q(1))],
                    [(-1,q(1,2)),(3,q(3,2))],
                    [(-2,q(51,64)),(0,q(5,48)),(6,q(595,192))]):
        print('complex',complex_boundary_certificate(drivers),flush=True)
    print('PASS 4 complex boundary fans and strict spiral-period separations')
if __name__=='__main__':main()

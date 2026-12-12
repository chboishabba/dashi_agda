"""JMD/DASHI: exact chart-input analytic identities and bounded history receiver.
Never coerce an enclosed physical inverse to an algebraic physical state.
Classical ODE regularisation, Baker and differential radical invariants retained.
"""
from fractions import Fraction as Q
from functools import cmp_to_key
import sympy as S
from check_loewner_chart_admission import (
    validate,admitted_algebraic,reconstruct,normup)
from check_loewner_algebraic_phase import (
    Unknown,zero,sg,simp,unit,same_ray,fan_order,phase,difference,compare,
    critical_radii,boundary_roots,chart_factors)
from check_loewner_global_row_rank import (
    RowOracle,coords,complex_of,RAYS,rowset,rank,labels,opposite,active,row_from_signs)
from check_loewner_finite_history import field,inverse_coeff,germ,candidates,lie
from check_loewner_bounded_rows import bounded_rows
from check_loewner_exact_wall import exact_wall
from check_loewner_chart_cutoff import refine_rows


def regularized(drivers,r,a,b):
    # If z=r*u, alpha*r*z'=V(z), so u'=(V(r*u)-alpha*r*u)/(alpha*r²).
    F,D=field([(coords(p),w) for p,w in drivers],(a,b))
    sub={a:r*a,b:r*b};D=S.expand(D.subs(sub,simultaneous=True));alpha=-sum(w for p,w in drivers)
    out=[]
    for f,v in zip(F,(a,b)):
        numerator=S.Poly(S.expand(f.subs(sub,simultaneous=True)-alpha*r*v*D),r)
        assert numerator.nth(0)==0 and numerator.nth(1)==0
        out.append(S.expand(sum(c*r**(k[0]-2) for k,c in numerator.terms() if c)/alpha))
    assert D.subs(r,0)==1
    return tuple(out),D


def late_row(drivers,w):
    """Actual late chamber at exact chart input, including wall directions.
    For u=g(r*w)/r the first nonzero wall coefficient occurs by order
    2*n-1, or the wall is identically zero (Q1/Q2).
    """
    x,y=coords(w);initial=(sg(x),sg(y),sg(x-y))
    if all(initial) or zero(w):return row_from_signs(*initial)
    r,a,b=S.symbols('r a b');F,D=regularized(drivers,r,a,b)
    vs=(r,a,b);joint=(D,)+F;pt={r:0,a:x,b:y}
    def wall(p,s):
        if s:return s
        for k in range(1,2*len(drivers)):
            p=lie(p,joint,vs)
            v=sg(simp(p.subs(pt)))
            if v:return v
        return 0
    return row_from_signs(*(wall(p,s) for p,s in zip((a,b,a-b),initial)))


class ChartOracle(RowOracle):
    def __init__(self,drivers,w,v,depth):
        self.vs=S.symbols('r x y u v');r,a,b,c,d=self.vs
        self.x=coords(w);self.y=coords(v);self.pt=dict(zip(self.vs,(S.S.Zero,)+self.x+self.y))
        self.F,self.D=regularized(drivers,r,a,b);G,E=regularized(drivers,r,c,d)
        self.joint=(S.expand(self.D*E),)+tuple(S.expand(f*E) for f in self.F)+tuple(S.expand(g*self.D) for g in G)
        coeffs=set(k for f in self.joint for k in S.Poly(f,*self.vs).coeffs() if not k.is_Rational)
        self.K=S.QQ.algebraic_field(*sorted(coeffs,key=str)) if coeffs else S.QQ
        self.depth=depth;self.graphs=[];self.memo={}


def fan_to(drivers,factors,w,R,rays,max_n=128):
    """Visited sectors of the chart angular level curve for 0<|z|<R.
    R is a positive algebraic bound, not an asserted exact initial radius.
    At the outer endpoint no extra sector is counted just for a wall hit.
    """
    if zero(w):return ('origin',(),())
    rays=sorted([unit(a) for a in rays],key=cmp_to_key(fan_order))
    rays=[v for j,v in enumerate(rays) if j==0 or not same_ray(v,rays[j-1])]
    N=len(rays);target=[(S.S.One,w)];found=set();initial=None
    for j,eta in enumerate(rays):
        if same_ray(w,eta):initial=j;break
    if initial is None:
        found.add(next(((j-1)%N for j,v in enumerate(rays) if fan_order(w,v)<0),N-1))
    for j,eta in enumerate(rays):
        roots=critical_radii(drivers,eta,R)
        if roots is None:
            if initial==j:return ('ray',tuple(rays),(j,))
            continue
        endpoints=[phase(factors,simp(r*eta),eta) for r in [S.S.Zero]+roots+[R]]
        for k in range(-2,3):
            signs=[compare(difference(a,target,k),max_n) for a in endpoints]
            if signs[0]==0:
                assert initial==j and signs[1]!=0
                found.add((j-1)%N if signs[1]>0 else j)
            for a,b in zip(signs,signs[1:]):
                if a*b<0:found.update(((j-1)%N,j))
            for i in range(1,len(signs)-1):
                if signs[i]==0 and signs[i-1]*signs[i+1]<0:found.update(((j-1)%N,j))
    assert found
    return 'sectors',tuple(rays),tuple(sorted(found))


def fan_bounds(drivers,factors,w,cert,max_n=128):
    if zero(w):return [],[]
    z,e=cert['center'],cert['radius'];up=normup(z)+e;lo=max(Q(0),normup(z)-Q(1,1<<64)-e)
    upper=rowset(fan_to(drivers,factors,w,S.Rational(up),RAYS,max_n))
    lower=rowset(fan_to(drivers,factors,w,S.Rational(lo),RAYS,max_n)) if lo>0 else []
    assert set(lower)<=set(upper)
    if lower!=upper:
        try:
            witness=exact_wall(factors,w,RAYS,S.Rational(lo),S.Rational(up),max_n=max_n)
            if witness is not None:
                exact=rowset(fan_to(drivers,factors,w,witness[0],RAYS,max_n))
                assert set(lower)<=set(exact)<=set(upper)
                return exact,exact
        except Unknown:
            pass # retain the already certified outer/inner bounds
        try:
            return refine_rows(drivers,factors,w,S.Rational(lo),S.Rational(up),RAYS,lower,upper,max_n)
        except Unknown:
            pass # no guessed exact coincidence
    return lower,upper


def decide_chart(drivers,w,v,depth=3,max_n=128,**kwargs):
    """Exact chart candidates with enclosing physical inverses, partial decision."""
    try:
        drivers=validate(drivers);w,v=admitted_algebraic(w),admitted_algebraic(v)
        sx,cx=reconstruct(drivers,w,max_n=max_n,**kwargs)
        sy,cy=reconstruct(drivers,v,max_n=max_n,**kwargs)
        if sx in ('outside','boundary') or sy in ('outside','boundary'):return 'invalid','chart range'
        if sx!='inside' or sy!='inside':return 'unknown','inverse enclosure'
        if zero(w-v):return 'equal','chart identity'
        oracle=ChartOracle(drivers,w,v,depth)
        for eta in (S.S.One,RAYS[2],RAYS[4]):
            T=S.Matrix.hstack(*[S.Matrix(coords(simp(eta**2*S.conjugate(z)))) for z in (S.S.One,RAYS[2])])
            if oracle.graph(T):break
        a,b=late_row(drivers,w),late_row(drivers,v)
        if a is None or b is None:
            return ('equal','invisible late rays') if a is None and b is None else ('distinct','late visibility')
        if a[1]!=b[1] or oracle.identity(a[0],b[0]) is False:return 'distinct','late chart germ'
        factors=chart_factors(drivers,boundary_roots(drivers))
        lx,ux=fan_bounds(drivers,factors,w,cx,max_n)
        ly,uy=fan_bounds(drivers,factors,v,cy,max_n)
        # A positive-ray crossing forces identity for equal complete histories.
        if rank(lx)==2 or rank(ly)==2:return 'distinct','rank-two rigidity'
        result,reason=bounded_rows(lx,ux,ly,uy,oracle.identity)
        if result=='equal' and reason=='bounded rank-one labels' and lx==ux and ly==uy:
            return result,'chart rank-one'
        return result,reason
    except Unknown as e:return 'unknown',str(e)


def main():
    D=[(S.S.One,S.S.One),(S.I,S.S.One),(-S.I,S.S.One)]
    w=S.Rational(1,8)+S.I/32;v=S.conjugate(w)
    oracle=ChartOracle(D,w,v,2)
    T=S.Matrix([[1,-1],[0,-1]])
    assert oracle.graph(T) and oracle.identity((1,-1),(1,0)) is True
    D2=[(S.S.One,S.S.One),(S.I,S.Integer(2))]
    assert ChartOracle(D2,w,v,2).identity((1,-1),(1,0)) is False
    # Actual algebraic candidate output from Q's finite-history receiver.
    ds=[((S.S.One,S.S.Zero),S.S.One),((S.S.Zero,S.S.One),S.Integer(2))]
    g=inverse_coeff(ds,4);ww=(S.Rational(1,8),S.Rational(1,32))
    obs=germ(g,ww,0,1);cs=candidates(g,obs,0)
    assert ww in cs
    for p in cs:
        status,cert=reconstruct([(complex_of(z),b) for z,b in ds],complex_of(p),N=64)
        assert status=='inside' and cert['margin']>0
    print('PASS',len(cs),'actual finite chart candidates reconstructed; 2 regularized row identity controls',flush=True)
    # Actual chart-input history decision for non-antipodal reflection.
    result=decide_chart(D,w,v,N=64);print('reflection',result,flush=True);assert result==('equal','chart rank-one')
    result=decide_chart(D2,w,v,N=64);print('asymmetry',result,flush=True);assert result[0]=='distinct'
    D3=[(-S.S.One,S.S.One)]
    z=(1+S.I)/2;target=simp(z/(1-z)**2)
    f=chart_factors(D3,[S.S.One])
    assert rank(rowset(fan_to(D3,f,target,S.Rational(7,10),RAYS)))==2
    # The lower radius is strictly below |z|, so this proves a positive-ray crossing.
    q=S.Rational
    assert late_row([(S.I,S.S.One)],q(1,8))==((1,0),0)
    assert late_row([(-S.I,S.S.One)],q(1,8))==((1,-1),0)
    assert late_row([(S.I,S.S.One)],-q(1,8))==((0,-1),2)
    assert late_row([(S.S.One,S.S.One)],-q(1,8)) is None
    p=(1+S.I)/S.sqrt(2)
    assert late_row([(p,S.S.One),(-p,S.S.One)],q(1,8))==((1,0),0)
    print('PASS chart-input global decision controls and five late-wall fixtures',flush=True)
if __name__=='__main__':main()

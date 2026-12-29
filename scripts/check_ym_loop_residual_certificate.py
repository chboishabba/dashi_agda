#!/usr/bin/env python3
"""Exact signed inverse-quadratic Taylor residual and native moment envelopes.
Pinned moments are from the executed actual averaged Laurent owner; this
standalone check does not recompute its lattice or the complete loop integral.
"""
from fractions import Fraction as F
from itertools import product
import sympy as S

MOMENTS = list(map(S.Rational, (
    '45', '24597/640', '54488599/1638400',
    '30559213551/1048576000', '277512584476791/10737418240000')))


def moment_bounds(moments=MOMENTS, b=S.Integer(40), lower=S.Rational(1,48)):
    """Degree-four endpoint-polynomial enclosures of tr H^-1.
    For R=I-H/b, integrate polynomials using the five actual moments.
    """
    x,a,c=S.symbols('x a c')
    rho=1-lower/b
    r=1+(x-1)*(a+c*x)
    values=[]
    polys=[]
    for side,h in ((-1,x*r*r),(1,(x-rho)*r*r/(1-rho))):
        p=S.Poly(S.cancel((1-h)/(1-x)),x)
        value=sum(coef*moments[ex[0]] for ex,coef in p.terms())/b
        H=S.hessian(side*value,(a,c))
        assert H[0,0]>0 and H.det()>0
        sol=S.solve([S.diff(value,a),S.diff(value,c)],(a,c))
        rr=S.Poly(r.subs(sol),x); pp=S.Poly(p.as_expr().subs(sol),x)
        assert rr.eval(1)==1 and pp.degree()<=4
        hh=S.Poly((x if side==-1 else (x-rho)/(1-rho))*rr.as_expr()**2,x)
        assert S.expand(1-(1-x)*pp.as_expr()-hh.as_expr())==0
        values.append(S.factor(value.subs(sol)))
        polys.append((rr,pp))
    return values,polys


def dot(x,y): return (x.T*y)[0]


# Sparse Laurent polynomials: displacement -> exact SymPy matrix.
# Real external p Taylor coefficients, not the formal t=i*p convention.
def lp_add(a,b):
    c={k:v.copy() for k,v in a.items()}
    for k,v in b.items(): c[k]=c[k]+v if k in c else v.copy()
    return {k:v for k,v in c.items() if not v.is_zero_matrix}


def lp_scale(a,s): return {k:s*v for k,v in a.items()}


def lp_mul(a,b):
    c={}
    for k,v in a.items():
        for l,w in b.items():
            n=tuple(x+y for x,y in zip(k,l)); t=v*w
            c[n]=c[n]+t if n in c else t
    return {k:v for k,v in c.items() if not v.is_zero_matrix}


def lp_sharp(a): return {tuple(-v for v in k):m.conjugate().T for k,m in a.items()}


def lp_pair(a,b):
    return S.simplify(sum(S.trace(v.conjugate().T*b[k]) for k,v in a.items() if k in b))


def lp_cap(a):
    # Sum absolute row/column Schur caps of Laurent coefficients.
    def abs_cap(x): return abs(S.re(x))+abs(S.im(x))
    return sum(max(max(sum(abs_cap(v[i,j]) for j in range(v.cols)) for i in range(v.rows)),
                   max(sum(abs_cap(v[i,j]) for i in range(v.rows)) for j in range(v.cols))) for v in a.values())


def jet_mul(a,b):
    out=[]
    for n in range(3):
        c={}
        for k in range(n+1): c=lp_add(c,lp_mul(a[k],b[n-k]))
        out.append(c)
    return out


def jet_pair(a,b,n): return S.simplify(sum(lp_pair(a[k],b[n-k]) for k in range(n+1)))


def sqrt_up(q,den=10**8):
    from math import isqrt
    q=S.Rational(q); assert q>=0
    n=(int(q.p)*den**2+int(q.q)-1)//int(q.q)
    a=isqrt(n)
    return S.Rational(a+(a*a<n),den)


def bubble_certificate(HL,HR,B,X,mL,mR):
    """CT of [p²] tr(G_L B G_R B*), for actual rational Laurent jets.
    Caller supplies proved H_L(0)>=mL I,H_R(0)>=mR I on real torus.
    HL,HR must be Hermitian for real p. No pointwise inverse evaluated.
    X is a proposed degree-two solve jet (rationalize before use).
    """
    assert mL>0 and mR>0
    AX=jet_mul(jet_mul(HL,X),HR)
    R=[lp_add(b,lp_scale(a,-1)) for b,a in zip(B,AX)]
    val=2*S.re(jet_pair(B,X,2))-S.re(jet_pair(X,AX,2))
    r=[sqrt_up(lp_pair(v,v)) for v in R]
    l,h=list(map(lp_cap,HL)),list(map(lp_cap,HR))
    c1=l[0]*h[1]+l[1]*h[0]
    c2=l[0]*h[2]+l[1]*h[1]+l[2]*h[0]
    m=mL*mR
    err=(r[1]**2+2*r[0]*r[2])/m+2*c1*r[0]*r[1]/m**2+(c1**2/m**3+c2/m**2)*r[0]**2
    return S.simplify(val-err),S.simplify(val+err)


def tadpole_certificate(H,C,P,m):
    """CT tr(H^-1 C) enclosure; H,C Hermitian, H>=m I.
    P proposed inverse polynomial; C is the actual signed Taylor insertion.
    """
    assert m>0
    k=next(iter(H)); n=H[k].rows; I={(0,)*len(k):S.eye(n)}
    PS=lp_sharp(P)
    L=lp_add(lp_add(P,PS),lp_scale(lp_mul(lp_mul(PS,H),P),-1))
    R=lp_add(I,lp_scale(lp_mul(H,P),-1))
    v=S.re(lp_pair(C,L)); e=lp_cap(C)*lp_pair(R,R)/m
    return S.simplify(v-e),S.simplify(v+e)


def run():
    count=0
    (lo,hi),polys=moment_bounds()
    old_lo=sum(MOMENTS[:4])/40; old_hi=old_lo+48*MOMENTS[4]
    assert old_lo<lo<hi<old_hi; count+=1
    assert lo==S.Rational(1527679258944355955669,103988576935207041320); count+=1
    assert hi==S.Rational(481030772597666085744,1117149919200660941); count+=1
    print('actual pinned Laurent moments: inverse trace interval',lo,hi,flush=True)
    print('decimal',float(lo),float(hi),'prior',float(old_lo),float(old_hi),flush=True)
    # independent scalar spectral measures: verify optimized degree-four bound
    # and both polynomial pointwise sign identities with rational nodes.
    x=S.symbols('x');rho=S.Rational(1919,1920)
    for j in range(65):
        v=rho*j/64
        assert polys[0][1].eval(v)<=1/(1-v)<=polys[1][1].eval(v);count+=1
    # Exact real symmetric Taylor quadratic form; noncommuting A_j.
    for i,j in product(range(-2,3),repeat=2):
        A0=S.Matrix([[4,1],[1,3]])
        A1=S.Matrix([[i,1],[1,j]])/4
        A2=S.Matrix([[j,2],[2,-i]])/5
        G0=A0.inv();G1=-G0*A1*G0;G2=G0*A1*G0*A1*G0-G0*A2*G0
        A=[A0,A1,A2];G=[G0,G1,G2]
        def apply(B,v):return [sum((B[k]*v[n-k] for k in range(n+1)),S.zeros(2,1)) for n in range(3)]
        def pair(u,v):return [sum(dot(u[k],v[n-k]) for k in range(n+1)) for n in range(3)]
        for a,b in product(range(-1,2),repeat=2):
            rhs=[S.Matrix([1,a]),S.Matrix([b,1]),S.Matrix([a,b])/3]
            exact=apply(G,rhs)
            for den in (2,8):
                approx=[v+S.Matrix([a+1,b-1])/den**(n+1) for n,v in enumerate(exact)]
                Ax=apply(A,approx);r=[v-w for v,w in zip(rhs,Ax)]
                e=pair(r,apply(G,r));q=pair(rhs,exact)
                bx=pair(rhs,approx);xAx=pair(approx,Ax)
                assert all(q[k]==2*bx[k]-xAx[k]+e[k] for k in range(3));count+=3
                # |A1|_op, |A2|_op <= max absolute row sum; m=2 is safe.
                m=S.Integer(2);c1=max(sum(abs(A1[k,l]) for l in range(2)) for k in range(2));c2=max(sum(abs(A2[k,l]) for l in range(2)) for k in range(2))
                # l1 residuals give exact rational upper caps for l2.
                R=[sum(map(abs,v)) for v in r]
                bound=(R[1]**2+2*R[0]*R[2])/m+2*c1*R[0]*R[1]/m**2+(c1**2/m**3+c2/m**2)*R[0]**2
                assert abs(e[2])<=bound;count+=1
                assert 0<=e[0]<=R[0]**2/m;count+=1
    # A bubble is a quadratic form of the matrix operator H_L X H_R.
    for i,j in product(range(1,5),repeat=2):
        H=S.Matrix([[i+2,1],[1,3]]);J=S.Matrix([[j+2,-1],[-1,4]])
        B=S.Matrix([[i,j],[1,-2]]);X=H.inv()*B*J.inv()
        tr=lambda a:S.trace(a)
        assert H*X*J==B;count+=1
        assert tr(B.T*X)==tr(H.inv()*B*J.inv()*B.T);count+=1
        Y=X+S.ones(2)/7;R=B-H*Y*J
        assert tr(B.T*X)==2*tr(B.T*Y)-tr(Y.T*H*Y*J)+tr(R.T*H.inv()*R*J.inv());count+=1
        assert 0<=tr(R.T*H.inv()*R*J.inv())<=tr(R.T*R);count+=1
    # Execute Laurent certificate on exact constant matrices and a nonconstant
    # polynomial with an exact soluble bubble B=H_L X H_R.
    z=(0,); plus=(1,); minus=(-1,)
    for i,j in product(range(1,5),repeat=2):
        H=[{z:S.Matrix([[i+2,1],[1,3]])},{z:S.eye(2)/3},{}]
        J=[{z:S.Matrix([[j+2,-1],[-1,4]])},{z:S.eye(2)/4},{}]
        X=[{z:S.eye(2),plus:S.ones(2)/8},{minus:S.eye(2)/7},{z:S.ones(2)/5}]
        B=jet_mul(jet_mul(H,X),J)
        truth=jet_pair(X,B,2)
        lo1,hi1=bubble_certificate(H,J,B,X,S.Integer(1),S.Integer(1))
        assert lo1==truth==hi1;count+=1
        Y=[lp_add(v,{z:S.ones(2)/50}) for v in X]
        lo1,hi1=bubble_certificate(H,J,B,Y,S.Integer(1),S.Integer(1))
        assert lo1<=truth<=hi1;count+=1
        P={z:H[0][z].inv()};C={z:S.Matrix([[i,j],[j,-1]])}
        lo1,hi1=tadpole_certificate(H[0],C,P,S.Integer(1))
        assert lo1==S.trace(H[0][z].inv()*C[z])==hi1;count+=1
        lo1,hi1=tadpole_certificate(H[0],C,lp_add(P,{plus:S.eye(2)/10}),S.Integer(1))
        assert lo1<=S.trace(H[0][z].inv()*C[z])<=hi1;count+=1
    print('PASS',count,'exact rational assertions; pinned moments and finite comparators only',flush=True)

if __name__=='__main__':run()

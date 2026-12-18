#!/usr/bin/env python3
"""Exact W65-conditional scalar/complement bounds and local residual Gram engine.
No actual frozen coarse residual matrix or full coercivity certificate claimed.
"""
from fractions import Fraction as Q
from dataclasses import dataclass

@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q
    def __post_init__(self):
        object.__setattr__(self,'lo',Q(self.lo)); object.__setattr__(self,'hi',Q(self.hi))
        assert self.lo<=self.hi
    def __add__(self,o):
        o=iv(o); return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,o): return self+-iv(o)
    def __rsub__(self,o): return iv(o)+-self
    def __mul__(self,o):
        o=iv(o); x=[self.lo*o.lo,self.lo*o.hi,self.hi*o.lo,self.hi*o.hi]; return I(min(x),max(x))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=iv(o); assert o.lo*o.hi>0; return self*I(1/o.hi,1/o.lo)
    def __pow__(self,k):
        assert k>=0
        out=iv(1)
        for _ in range(k):out=out*self
        return out

def iv(x):return x if isinstance(x,I) else I(Q(x),Q(x))

def scalar_bounds():
    # From W59, W62, W65: regular matched interior, q in [.001,.004],
    # F,A>.999, N<=1, W<=1.001, t<=.05, C<=26, m_KK in [.96,1].
    # W59 J'' in [5,35], tuned zeros, |V'|<=.01, 0<=V<=.001.
    # b-1<=.034, b' in [8.16,8.20], alpha<=.817.
    assert 1/(1-Q('.817')*Q('.004'))-1<Q('.0034')
    assert 10*Q('.817')/(1-Q('.817')*Q('.004'))<Q('8.20')
    assert 5*Q('8.16')**2-3*Q('.817')*35*Q('.034')*Q('8.20')>0
    # Hence V''>=0 and V'>=0. Log mass curvature >=0 by j>=alpha.
    # rho via rationalized cutoff and integral x^2(1-x^2)/2=1/15.
    t=Q('.05'); P=Q('.224'); e=Q('1.025'); C=Q(26)
    assert P*P>=t and e*e>=1+t
    rho=4*Q(22,7)*C*t*t*P*e/15
    Jabs=9*rho/Q('.96'); A2=rho/4; pr=rho/3
    F=Q('.999'); W=Q('1.001'); A=F
    assert W*W*F>1
    v=W*Jabs/(3*A) # flux and V'>=0, q'<0
    assert v<Q('.04')
    # |r(F nu'+F'/2)| <= 2m/r + r^2 (rho+p+2V)/2.
    K=(1-F)+(rho+pr+2*Q('.001'))/2
    # D/W from W57 and the Einstein identity A'/r=W(2m/r^3+(p-rho)/2-V).
    # E_qq>=0; positive mass term discarded. J,S<=0, q'<=0.
    neg=v*Jabs+A2*v*v+v*v+K*v*v+2*v*Q('.01')+rho/2+Q('.001')
    Din=-W*neg
    # W62 exterior bounds |q|<=.001, |q'|,|r q'|<=.0018, W>=1, V''>=.0357.
    ext=Q('.0357')-Q('.0403')*Q('.001')**2/2-Q('.0018')**2-2*Q('.0018')*Q('.0403')*Q('.001')
    mu=Q('.2'); g=Q('.89'); target=g*mu*mu
    # int_0^1 y² <= (1/2) int_0^1 y'², from y(0)=0.
    assert ext>=target and A-max(Q(0),target-Din)/2>=g
    # Entire half-line pure scalar G >= g ||y||_mu².
    # Complement mixed bound, occupied interval only. |ell| <= 9 + v*e/2.
    vol=4*Q(22,7)*P**3/3
    assert Q('1.001')**2*F>1
    b0=C*vol*(9+v*e/2)**2*Q('1.001')
    b2=C*vol*e**2*Q('1.001')/4
    # q'/r + q'' = (V'+S)/F - q'/r - (nu'+F'/2F)q'.
    d=(Jabs+2*A2*v)/F+2*((Q('.01')+Jabs)/F+v+K*v/F)
    assert b0<Q('10.1')**2 and b2<Q('.58')**2
    # 128 equal cells, local Poincare, exterior kernel annihilated modulo E.
    bcomp=(Q('10.1')+Q('.58')*d)/(128*Q('3.14'))
    assert bcomp<Q('.027')
    # Remaining target: residual coarse Gram <= .64 times exact hybrid norm matrix.
    a0=Q('.95'); bc=Q('.64'); mix2=bc+Q('.027')**2
    assert mix2<Q('.81')**2
    schur=g-mix2/a0; assert schur>Q('.21')
    joint=Q('.08'); assert 2*joint<=a0 and joint*(1+2*(Q('.81')/a0)**2)<=Q('.21')
    print('conditional coefficient bounds rho,J,|qprime/r|,Dinside,Doutside:',*[float(x) for x in (rho,Jabs,v,Din,ext)])
    print('pure scalar lower',float(g),'complement mixed norm upper',float(bcomp))
    print('IF coarse residual Gram <= .64 M: Schur >= .21, joint >= .08; unused margin',float(schur-Q('.21')))

# Polynomials in U=x^2, V=x^2(1-z^2), with interval coefficients.
def add(p,q):
    out=p.copy()
    for k,v in q.items():out[k]=out.get(k,iv(0))+v
    return out

def mul(p,q):
    out={}
    for (i,j),a in p.items():
        for (k,l),b in q.items():
            key=i+k,j+l; out[key]=out.get(key,iv(0))+a*b
    return out

def scale(p,c):return {k:v*iv(c) for k,v in p.items()}
def power(p,n):
    out={(0,0):iv(1)}
    for _ in range(n):out=mul(out,p)
    return out

def angular(j):
    a=Q(2)
    for k in range(1,j+1):a*=Q(2*k,2*k+1)
    return a

def moment(i,j,t,K=16):
    """Integral x² U^i V^j/(1+t U) dx dz, x=[0,1], z=[-1,1]."""
    t=iv(t); assert 0<=t.lo<=t.hi<=Q('.05') and K%2==0
    def series(x,n):return sum((-x)**k/Q(2*(i+j+k)+3) for k in range(n+1))
    # Denominator monotonic in t; alternating geometric truncations.
    return I(angular(j)*series(t.hi,K+1),angular(j)*series(t.lo,K))

def residual(E0,L0,N2,m,mq,r,v,eta,tail,fit,t):
    """Numerator E(B_y-T_y). E²=E0(1+tU), L²=L0 V.
    v=q'/r. fit is frozen polynomial in E²,L² (T=fit/E).
    eta=y/r and tail=int_r^1 d(s)y(s)ds are cell enclosures.
    """
    E0,L0,N2,m,mq,r,v,eta,tail,t=map(iv,(E0,L0,N2,m,mq,r,v,eta,tail,t))
    E={(0,0):E0,(1,0):E0*t}; L={(0,1):L0}
    out={(0,0):N2*(m*mq+r*r*v*m*m/2)*eta}
    out=add(out,scale(L,N2*v*eta/2)); out=add(out,scale(E,-tail/2))
    for (i,j),c in fit.items():out=add(out,scale(mul(power(E,i),power(L,j)),-iv(c)))
    return out

def integrate(p,t):return sum((c*moment(i,j,t) for (i,j),c in p.items()),iv(0))

def cell_gram(residuals,t,weight):
    """weight encloses 2*pi*C*r²*P³/(sqrt(F)*N²*m²), integrated over r
    by enclosing it on a radial cell and multiplying by the cell width.
    All residual coefficients must likewise enclose the entire radial cell.
    """
    n=len(residuals); w=iv(weight); assert w.lo>=0
    R=[[iv(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i,n):R[i][j]=R[j][i]=w*integrate(mul(residuals[i],residuals[j]),t)
    return R

def stiffness(n,mu=Q('.2')):
    # Uniform piecewise-linear nodes j/n on [0,1], zero left trace;
    # exp[-mu(r-1)] beyond 1. Exact hybrid norm (no mass term inside).
    M=[[Q(0) for _ in range(n)] for _ in range(n)]
    for j in range(n):
        M[j][j]+=n
        if j>0:
            M[j-1][j-1]+=n; M[j-1][j]-=n; M[j][j-1]-=n
    M[-1][-1]+=mu
    return M

def positive_ldl(A):
    # Interval LDL without pivoting; strict positive pivots suffice for every
    # real symmetric matrix in the enclosure. Failure is inconclusive.
    n=len(A); L=[[iv(0) for _ in range(n)] for _ in range(n)]; D=[]
    for j in range(n):
        d=A[j][j]-sum((L[j][k]*L[j][k]*D[k] for k in range(j)),iv(0))
        if d.lo<=0:return False
        D.append(d); L[j][j]=iv(1)
        for i in range(j+1,n):L[i][j]=(A[i][j]-sum((L[i][k]*L[j][k]*D[k] for k in range(j)),iv(0)))/d
    return True

def fixtures():
    assert angular(0)==2 and angular(1)==Q(4,3) and angular(2)==Q(16,15)
    assert moment(0,0,0)==iv(Q(2,3)) and moment(0,1,0)==iv(Q(4,15))
    t=Q('.05'); a=moment(0,0,t); assert a.hi-a.lo< Q('1e-20')
    # Exact algebra control: E*B_y has constant, U and V coefficients.
    r=residual(Q(1),Q(1,100),1,1,-2,Q(1,2),-1,1,2,{},t)
    assert r=={(0,0):iv(Q(-25,8)),(1,0):iv(-t),(0,1):iv(Q(-1,200))}
    fit={(0,0):Q(-17,8),(1,0):-1,(0,1):Q(-1,2)}
    rr=residual(1,Q(1,100),1,1,-2,Q(1,2),-1,1,2,fit,t)
    assert all(v==iv(0) for v in rr.values())
    # Exact local Gram and interval positivity controls, not W65 physical data.
    p=[{(0,0):iv(1)},{(1,0):iv(1)}]; G=cell_gram(p,0,1)
    assert G==[[iv(Q(2,3)),iv(Q(2,5))],[iv(Q(2,5)),iv(Q(2,7))]]
    M=stiffness(2); assert M==[[4,-2],[-2,Q(11,5)]]
    assert positive_ldl([[iv(Q(16,25)*M[i][j])-G[i][j]/4 for j in range(2)] for i in range(2)])
    assert not positive_ldl([[iv(Q(1,100)*M[i][j])-G[i][j] for j in range(2)] for i in range(2)])
    # Check all moments required for squaring degree-4-by-4 invariant fits.
    for i in range(9):
        for j in range(9):
            z=moment(i,j,t); assert z.lo>0 and z.hi-z.lo<Q('1e-20')
    print('PASS: exact local moment/Gram identities, zero residual and positive/negative LDL controls (synthetic fixtures)')

if __name__=='__main__':
    scalar_bounds(); fixtures()
    print('PASS: W66 reduced conditional certificate; actual frozen coarse Gram still open')

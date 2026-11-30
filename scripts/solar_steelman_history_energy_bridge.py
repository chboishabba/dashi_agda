"""Exact energy-core/ambient-tail comparison for the existing history carrier.

Internal state norm max(scale*sqrt(xc^T P xc), ||xt||inf). Initial
history remains ratio infinity. Conversion at whole propagation boundaries
keeps the existing compatible-section, clock and nonlinear ambient norm.
No physical-source or strict-return assertion.
"""
import sympy as S
from math import isqrt
from solar_steelman_history_polynomial_defect import bernstein_extrema,logarithmic_norm
from solar_steelman_history_harmonic_enclosure import s

def rational(x):
    x=S.sympify(x)
    if x.is_Rational is not True:raise TypeError('exact rational metric bound')
    return x

def sqrt_up(x,bits=40):
    x=rational(x)
    if x<0:raise ValueError('negative quadratic upper bound')
    p,q=map(int,x.as_numer_denom());scale=1<<bits
    n=(p*scale*scale+q-1)//q
    k=isqrt(n)
    return S.Rational(k+(k*k<n),scale)

def exact_matrix(A):
    A=S.Matrix(A)
    if A.rows!=A.cols or A!=A.T or any(v.is_Rational is not True for v in A):
        raise ValueError('exact symmetric rational metric required')
    return A

def positive_inverse(A):
    A=exact_matrix(A)
    # Existing Foster branches are strictly diagonally dominant. Whitney
    # blocks use exact LDL; H uses the original constant/enrichment Schur.
    if not all(A[i,i]>sum(abs(A[i,j]) for j in range(A.cols) if j!=i) for i in range(A.rows)):
        L,D=A.LDLdecomposition(hermitian=False)
        if any(D[j,j]<=0 for j in range(A.rows)) or L*D*L.T!=A:
            raise ValueError('metric not SPD')
    I=A.inv(method='DM')
    if A*I!=S.eye(A.rows):raise ValueError('metric inverse mismatch')
    return I

def inverse_diagonal(A,split=None):
    A=exact_matrix(A)
    if split is None:return list(positive_inverse(A).diagonal())
    if not 0<split<A.rows:raise ValueError('invalid material split')
    H0=A[:split,:split];C=A[:split,split:];H1=A[split:,split:]
    J=positive_inverse(H0);F=J*C
    K=H1-C.T*F;Ki=positive_inverse(K)
    # Block inverse diagonal from the exact SPD Schur factorization.
    return list((J+F*Ki*F.T).diagonal())+list(Ki.diagonal())

def abs_rows(M):
    rows=[S.S.Zero]*M.rows
    for (i,j),v in M.todok().items():
        a,b=bernstein_extrema(v,s);rows[i]+=max(abs(a),abs(b))
    return rows

class EnergyBridge:
    def __init__(self,P,invdiag,scale=1):
        self.P=exact_matrix(P);self.n=P.rows;self.scale=rational(scale)
        if self.scale<=0 or len(invdiag)!=self.n or any(rational(v)<=0 for v in invdiag):
            raise ValueError('invalid metric comparison')
        # invdiag must come from the checked SPD block inverse above.
        self.invdiag=list(map(rational,invdiag))
        self.dual=[sqrt_up(v)/self.scale for v in self.invdiag]
        self.entries=[(i,j,abs(v)) for (i,j),v in self.P.todok().items()]
        self.up=max(S.S.One,self.core_gain([S.S.One]*self.n))
        self.down=max([S.S.One]+self.dual)
        self._checked_core=None
    def core_gain(self,rows):
        if len(rows)!=self.n or min(rows,default=0)<0:raise ValueError('bad core majorants')
        return self.scale*sqrt_up(sum(v*rows[i]*rows[j] for i,j,v in self.entries))
    def rescaled(self,scale):
        return EnergyBridge(self.P,self.invdiag,scale)
    def input_components(self,M):
        # Infinity input -> weighted state output.
        if M.rows<self.n:raise ValueError('state shape')
        rows=abs_rows(M)
        return self.core_gain(rows[:self.n]),max(rows[self.n:],default=0)
    def input_gain(self,M,error):
        return max(self.input_components(M))+self.up*rational(error)
    def tail_from_core(self,M):
        rows=[S.S.Zero]*M.rows
        for (i,j),v in M.todok().items():
            a,b=bernstein_extrema(v,s);rows[i]+=max(abs(a),abs(b))*self.dual[j]
        return max(rows,default=S.S.Zero)
    def couplings(self,A):
        n=self.n;core=A[:n,:n]
        if core!=self._checked_core:
            # Verify centre is constant and dissipative. The original Foster
            # storage weights turn port exchange into exact cancellation,
            # leaving only diagonal nonpositive source/load losses.
            if any(v.free_symbols for v in core.values()):raise ValueError('time dependent energy core')
            D=self.P*core+core.T*self.P
            if any(v!=0 and (i!=j or v>0) for (i,j),v in D.todok().items()):
                raise ValueError('core dissipation identity not established')
            self._checked_core=core.copy()
        c=self.core_gain(abs_rows(A[:n,n:]))
        t=logarithmic_norm(A[n:,n:],s)
        return c,t,self.tail_from_core(A[n:,:n])
    def mu(self,A,error):
        c,t,k=self.couplings(A)
        # Full ambient coefficient error converted as a state operator.
        # Do not discard uncertainty even when centre cancellation is exact.
        return max(c,t+k)+self.up*self.down*rational(error)

def original(m,a,scale=1,cached=None):
    from solar_steelman_boundary_weld import branch
    d=m['d'];hi,lo=a['rows']
    Ls,Ks=branch(S.Integer(2),S.Integer(1),-hi['X'][:1,:1])
    Lr,Kr=branch(S.Integer(1),S.Integer(2),-lo['X'][8:15,8:15])
    blocks=[('M',d['M'],None),('N',d['N'],None),
            ('2H',2*m['H'],d['W'].cols),
            ('Ls',Ls,None),('Ks',Ks,None),('xs',S.eye(1),None),('vs',S.eye(1),None),
            ('Lr',Lr,None),('Kr',Kr,None),('xr',S.eye(7),None),('vr',4*S.eye(7),None)]
    inv=[]
    for name,P,split in blocks:
        fn=lambda P=P,split=split:inverse_diagonal(P,split)
        values=fn() if cached is None else cached(name,fn)
        inv.extend(map(rational,values))
    P=S.diag(*(v for _,v,_ in blocks))
    return EnergyBridge(P,inv,scale)

def fixture():
    P=S.diag(1,4);A=S.Matrix([[0,4,0],[-1,0,0],[0,0,-2]])
    b=EnergyBridge(P,inverse_diagonal(P))
    assert b.mu(A,0)==0 and logarithmic_norm(A,s)==4
    assert b.mu(A,S.Rational(1,100))==b.up*b.down/100
    C=S.Matrix([[0],[1],[3]])
    assert b.input_gain(C,0)==3
    assert inverse_diagonal(S.Matrix([[2,1],[1,2]]),1)==[S.Rational(2,3)]*2
    try:b.mu(A+S.diag(1,0,0),0)
    except ValueError:pass
    else:raise AssertionError('nonpassive centre admitted')
    print('PASS exact energy norm, Schur inverse and dissipative core refusal controls')
if __name__=='__main__':fixture()

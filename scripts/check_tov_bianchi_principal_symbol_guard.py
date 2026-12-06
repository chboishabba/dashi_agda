"""W3.5 frozen principal-symbol guard for Bianchi residual-only closure.
Not an instability of original Einstein-matter dynamics: only shows why
an independent equal-order Sobolev energy cannot be inferred from Bianchi.
"""
import sympy as s

def main():
    c,k,t=s.symbols('c k t',positive=True)
    I=s.I
    # Principal part: A_t=c C_r, C_t=0, with c=N² f>0.
    P=s.Matrix([[0,c],[0,0]])
    assert P**2==s.zeros(2)
    assert P.rank()==1
    assert P.eigenvals()=={0:2}
    assert (s.eye(2)+I*k*t*P)==(I*k*t*P).exp()
    X0=s.Matrix([0,1]); Xt=(s.eye(2)+I*k*t*P)*X0
    assert s.simplify(Xt[0]-I*k*c*t)==0
    norm2=s.simplify((s.conjugate(Xt).T*Xt)[0])
    assert s.simplify(norm2-(1+k*k*c*c*t*t))==0
    assert s.limit(norm2,k,s.oo)==s.oo
    A0,C0,Cr=s.symbols('A0 C0 Cr',real=True)
    assert s.diff(A0+c*t*Cr,t)==c*Cr
    assert s.diff(C0,t)==0
    assert s.simplify(P*s.Matrix([A0,0]))==s.zeros(2,1)
    print('PASS nilpotent rank-one Bianchi principal symbol and k-growing Jordan mode')
    print('PASS one-derivative requirement; zero evolved momentum still closes')
    print('OPEN full Einstein-material hyperbolic symmetrizer and wall trace')

if __name__=='__main__':main()

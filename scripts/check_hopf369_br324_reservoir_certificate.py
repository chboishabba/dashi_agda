"""BR324 exact general finite magnetic-port/reservoir energy and work law.

A conditional matrix theorem pattern, not a source-verified physical bath.
"""
import sympy as s


def main():
    eta,gamma,kappa,delta,m1,m2=s.symbols('eta gamma kappa delta m1 m2',positive=True)
    g=s.symbols('g0:5',positive=True)
    G=s.diag(*g)
    C=s.Matrix([[1,1,0,0,0],[0,0,1,1,0]])
    K=s.Matrix([[1],[-1],[0],[0],[0]])
    H=s.Matrix([[0,0],[0,0],[1,0],[-1,0],[0,1]])
    # H need not Euclidean-normal by default: normalize column one.
    H[:,0]=H[:,0]/s.sqrt(2)
    assert C*K==s.zeros(2,1) and C*H==s.zeros(2,2)
    assert K.T*H==s.zeros(1,2) and H.T*H==s.eye(2)
    M=s.diag(m1)
    b=s.Matrix(s.symbols('b0:5',real=True))
    y=s.Matrix(s.symbols('y0:2',real=True))
    f=s.Matrix(s.symbols('f0:2',real=True))
    p=H.T*G*b
    q=K.T*G*b
    bd=-eta*K*M*q-gamma*H*p+kappa*H*y
    yd=-kappa*p-delta*y+f
    def z(A):return A.applyfunc(s.simplify)==s.zeros(*A.shape)
    assert z(C*bd)
    assert z(H.T*bd-(-gamma*p+kappa*y))
    work=(b.T*G*bd+y.T*yd)[0]
    diss=eta*(q.T*M*q)[0]+gamma*(p.T*p)[0]+delta*(y.T*y)[0]
    forcing=(y.T*f)[0]
    assert s.simplify(work+diss-forcing)==0
    badyd=kappa*p-delta*y+f
    assert s.simplify((b.T*G*bd+y.T*badyd)[0]+diss-forcing-2*kappa*(y.T*p)[0])==0
    vals={eta:s.Rational(1,5),gamma:s.Rational(2,25),kappa:s.Rational(3,5),delta:s.Rational(3,20),m1:2,m2:3}
    vals.update(dict(zip(g,[2,3,4,5,6])))
    vals.update(dict(zip(b,[1,-2,3,-4,5])))
    vals.update(dict(zip(y,[s.Rational(1,8),-s.Rational(1,10)])))
    vals.update(dict(zip(f,[s.Rational(1,20),s.Rational(1,25)])))
    assert diss.subs(vals)>0 and (y.T*p)[0].subs(vals)!=0
    print('BR324 exact source-conserving curl and signed harmonic-reservoir exchange PASS')
    print('BR324 positive dissipation',s.simplify(diss.subs(vals)),
          'signed external work',s.simplify(forcing.subs(vals)),
          'wrong-sign defect',s.simplify((2*kappa*(y.T*p)[0]).subs(vals)))

if __name__=='__main__':main()

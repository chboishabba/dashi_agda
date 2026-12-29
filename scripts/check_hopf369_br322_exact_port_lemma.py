"""BR322 exact nontrivial finite curl/harmonic port energy certificate.

Representative rational-polynomial matrix for general algebraic formula;
not an Agda theorem or a source-verified physical constitutive interface.
"""
import sympy as s


def main():
    g1,g2,g3,g4,eta,gamma,m1,m2=s.symbols(
        'g1 g2 g3 g4 eta gamma m1 m2',positive=True)
    b=s.Matrix(s.symbols('b0:4',real=True))
    G=s.diag(g1,g2,g3,g4)
    C=s.Matrix([[1,1,0,0]])
    K=s.Matrix([[1,0],[-1,0],[0,1],[0,0]])
    H=s.Matrix([0,0,0,1])
    M=s.diag(m1,m2)
    assert C*K==s.zeros(1,2) and C*H==s.zeros(1,1)
    assert K.T*H==s.zeros(2,1) and H.T*H==s.eye(1)
    q=K.T*G*b
    p=(H.T*G*b)[0]
    curl=-eta*K*M*q
    port=-gamma*H*p
    rate=curl+port
    assert C*rate==s.zeros(1,1)
    energy=s.expand((b.T*G*rate)[0])
    loss=s.expand(eta*(q.T*M*q)[0]+gamma*p*p)
    assert s.factor(energy+loss)==0
    signed_amplitude=s.expand((H.T*rate)[0])
    assert s.factor(signed_amplitude+gamma*p)==0
    assert s.factor(s.expand((H.T*curl)[0]))==0
    # The opposite harmonic sign injects strictly positive energy
    # whenever the signed port has nonzero energy conjugate.
    wrong=-eta*K*M*q+gamma*H*p
    assert s.factor((b.T*G*(wrong-rate))[0]-2*gamma*p*p)==0
    # Source-nontrivial, positive-domain witness with simultaneous curl
    # and harmonic losses; signs and all four magnetic degrees retained.
    value={g1:2,g2:3,g3:5,g4:7,eta:s.Rational(1,5),
           gamma:s.Rational(2,25),m1:3,m2:4}
    value.update(dict(zip(b,[2,-1,3,-4])))
    assert loss.subs(value)>0 and p.subs(value)!=0
    print('BR322 exact C K=C H=K.T H=0, C(rate)=0, port signed evolution and positive energy loss PASS')
    print('BR322 loss representative',s.factor(loss.subs(value)),
          'signed port',p.subs(value),
          'wrong-sign injected',s.factor((2*gamma*p*p).subs(value)))

if __name__=='__main__':main()

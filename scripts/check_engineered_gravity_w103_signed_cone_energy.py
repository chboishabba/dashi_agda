"""Original F8 scalar wall: signed characteristic pair and frozen energy algebra.
Exact algebra controls only, not a variable-time or native physical certificate.
"""
import argparse,json
from pathlib import Path
import sympy as S


def columns(K,w):
    # Packed order (00,11,22,33,44,03). Mixed normal entries are zero.
    B=S.Matrix([[-10*K,0],[-2*K,0],[-2*K,0],[-2*K,0],[4*K,0],[0,-6*w]])
    C=S.Matrix([[0,-6*w],[0,-2*w],[0,-2*w],[0,-2*w],[0,0],[-6*K,0]])
    D=S.Matrix([[-S.Rational(1,2)]*4+[0,0],[0,0,0,0,0,1]])
    E=S.Matrix([[0,0,0,0,0,1],[-S.Rational(1,2),-S.Rational(1,6),-S.Rational(1,6),-S.Rational(1,6),0,0]])
    return B,C,D,E


def weight(b,d):
    # d is a column. Positive completion retains the full orthogonal fibre.
    return d*d.T/(b.dot(d))+S.eye(len(b))-b*b.T/b.dot(b)


def exact():
    K,w=S.symbols('K w',positive=True);r=S.symbols('r',real=True);B,C,D,E=columns(K,w)
    ut,vt,ux,vx=S.symbols('ut vt ux vx',real=True)
    # Direct original principal mixed stress and symmetric Israel.
    dr=w*vx+K*ut;dp=w*vx/3+K*ut
    T=S.diag(-dr,dp,dp,dp);T[0,3]=-w*vt-K*ux;T[3,0]=-T[0,3]
    eta=S.diag(-1,1,1,1);g=2*eta*(-3*T+S.trace(T)*S.eye(4))
    raw=S.Matrix([g[0,0],g[1,1],g[2,2],g[3,3],S.trace(eta*g),g[0,3]])
    assert g==g.T and (raw-B*S.Matrix([ut,vt])-C*S.Matrix([ux,vx])).applyfunc(S.expand)==S.zeros(6,1)
    p=S.Matrix(S.symbols('p:6'));l=p[0];j=sum(p[1:4]);x=p[5]
    assert D*p==S.Matrix([-(l+j)/2,x]) and E*p==S.Matrix([x,-j/6-l/2])
    assert D*B==S.diag(8*K,-6*w) and E*C==S.diag(-6*K,4*w)
    G=((r*D+E)*(r*B+C)).applyfunc(S.expand)
    assert G==S.Matrix([[8*K*r*r-6*K,0],[0,4*w-6*w*r*r]])
    # Distinct characteristic cones; keep the exact signed diagonal and all cross columns.
    assert G.subs(r,1)[0,0]==2*K and G.subs(r,1/S.sqrt(3))[1,1]==2*w
    assert 8*S.Rational(11,12)-6==S.Rational(4,3)
    assert 4-6*S.Rational(5,12)==S.Rational(3,2)
    assert S.Rational(1,16)-3*S.Rational(11,12)+1==-S.Rational(27,16)
    assert S.Rational(1,16)-3*S.Rational(1,4)+S.Rational(1,3)==-S.Rational(17,48)
    # Exact positive completion on selected rational representatives of both cones and signs.
    fixtures=0
    for K0,w0 in ((S.Rational(1,7),S.Rational(1,12)),(S.Rational(1,8),S.Rational(1,16))):
        B0,C0,D0,E0=columns(K0,w0)
        for j0,rs in ((0,(S.Rational(1),S.Rational(24,25),S.Rational(26,25))), (1,(S.Rational(1,2),S.Rational(3,5),S.Rational(5,8)))):
            for rr0 in rs:
                for rr in (rr0,-rr0):
                    b=(rr*B0+C0)[:,j0];d=(rr*D0+E0)[j0,:].T;H=weight(b,d)
                    assert H*b==d and H==H.T
                    assert all(H[:i,:i].det()>0 for i in range(1,7));fixtures+=1
    # Independent complex boundary power identity, retaining arbitrary residual Fp-Dmat*m.
    # Numerical values are exact rationals; do not choose a solved material mode.
    power=0
    for j0,rr in ((0,S.Rational(1)),(0,-S.Rational(24,25)),(1,S.Rational(3,5)),(1,-S.Rational(1,2))):
        B0,C0,D0,E0=columns(S.Rational(1,7),S.Rational(1,12));b=(rr*B0+C0)[:,j0];d=(rr*D0+E0)[j0,:].T;H=weight(b,d)
        for gam in (S.Rational(1,3),S.Rational(5,4)):
            q=S.Rational(17,3);z=gam+S.I*q*rr;mu=2-S.I/7
            pp=S.Matrix([S.Rational(i+1,7)+S.I*S.Rational(2-i,5) for i in range(6)])
            s=(S.Integer(1),S.Rational(1,3))[j0];delta=z*z+s*q*q
            N=z*B0[:,j0]+S.I*q*C0[:,j0];F=z*D0[j0,:]+S.I*q*E0[j0,:];res=delta*mu-(F*pp)[0]
            lhs=-S.re(S.conjugate(z)*(S.conjugate(pp).T*H*N)[0]*mu)
            rhs=S.re(z*delta)*S.Abs(mu)**2-S.re(S.conjugate(z)*(S.conjugate(pp).T*(H*B0[:,j0]+D0[j0,:].T))[0]*gam*mu)-S.re(S.conjugate(z)*S.conjugate(res)*mu)
            assert S.simplify(lhs-rhs)==0;power+=1
    ga,om,q,s=S.symbols('gamma omega q s',real=True);z=ga+S.I*om
    assert S.expand(S.re(z*(z*z+s*q*q)))==S.expand(ga*(ga*ga-3*om*om+s*q*q))
    return dict(exact_column_controls=9,positive_weight_fixtures=fixtures,signed_power_fixtures=power,clock_pair='8K r^2-6K',acoustic_pair='4w-6w r^2',clock_margin='4K/3',acoustic_margin='3w/2',clock_work_margin='27/16',acoustic_work_margin='17/48',owner_replay=False,variable_time_scalar_admission=False,physical_admission=False)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();out=exact();a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()

"""Exact W102 boundary multiplier, vector energy and non-glancing algebra.
Written estimates in accompanying proof; no native or physical admission.
"""
import argparse,json
from pathlib import Path
import sympy as S


def exact():
    T,X,Y=S.symbols('T X Y', real=True);F=T+X;U=T-X;c=S.Rational(1,2)
    assert S.expand(T*X+c*(T*T+X*X-Y*Y)/2-(3*F*F/8-U*U/8-Y*Y/4))==0
    # Each dependent principal free derivative uses one preceding U and
    # one preceding tangential trace (rotated single Fourier axis).
    w0,w1,w2=4096,64,1
    assert w0==64*w1 and w1==64*w2
    dU=S.Rational(1,8)-S.Rational(9,8)/64
    dY=S.Rational(1,4)-S.Rational(9,2)/64
    assert dU==S.Rational(55,512) and dY==S.Rational(23,128)
    x,y,h,v,vt,b,B,w,K,pi=S.symbols('x y h v vt b B w K pi',real=True)
    # Original wall material mixed components and unsymmetrized Israel.
    T0=w*(x-vt+b*v);T1=w*(vt-b*v)+K*x
    a=6*T0+(1/B-B)*x;d=-6*T1+(B-1/B)*x
    g=S.expand((a+d)/2);sk=S.expand((a-d)/2)
    assert S.simplify(g.subs(vt,pi+x)-(-3*(w+K)*x-6*w*pi+6*w*b*v))==0
    assert S.simplify(sk.subs(K,(B-1/B)/3-w))==0
    xd=S.symbols('xd',real=True)
    vtt=xd+b*vt-b*b*v;pid=S.expand(vtt-xd).subs(vt,pi+x)
    assert S.expand(pid-b*(pi+x)+b*b*v)==0
    # Inner flux correction in exact shifted variables, coefficient derivatives retained.
    t=S.symbols('t',real=True);Xf,Vf,Pf=[S.Function(q)(t) for q in ('x','v','pi')];A,C,H,J=[S.Function(q)(t) for q in ('A','C','H','J')]
    g=A*Xf+C*Pf+H*Vf
    corr=J*(A*Xf**2/2+Xf*(C*Pf+H*Vf))
    rem=S.expand(S.diff(corr,t)-J*S.diff(Xf,t)*g)
    assert not rem.has(S.diff(Xf,t))
    # The scalar/longitudinal derivative cancellation ansatz has opposite
    # material sign for the two modes, independent of positive weights.
    K,w=S.symbols('K w',positive=True);D=S.Matrix([[-S.Rational(1,2)]*4+[0,0],[0,0,0,0,0,1]])
    Bm=S.Matrix([[-10*K,0],[-2*K,0],[-2*K,0],[-2*K,0],[4*K,0],[0,-6*w]])
    assert D*Bm==S.diag(8*K,-6*w)
    # Non-glancing first order normal change. p'=lambda(a+-a-).
    lam,ld,r,s,m=S.symbols('lambda ld r s m',nonzero=True);ap,am=S.symbols('ap am')
    p=ap+am;pn=lam*(ap-am);pnn=lam**2*p+r*p+s*pn+m
    apd=S.expand((pn+pnn/lam-pn*ld/lam**2)/2)
    amd=S.expand((pn-pnn/lam+pn*ld/lam**2)/2)
    assert S.simplify(apd-lam*ap-(r*p+s*pn+m-pn*ld/lam)/(2*lam))==0
    assert S.simplify(amd+lam*am+(r*p+s*pn+m-pn*ld/lam)/(2*lam))==0
    return dict(exact_controls=8,outer_group_weights=[w0,w1,w2],outer_U_margin=str(dU),outer_tangential_margin=str(dY),vector_flux_cancellation=True,scalar_ansatz_DB=['8K','-6w'],normal_split_identity=True,full_scalar_vector_admission=False,physical_admission=False)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();out=exact();a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()

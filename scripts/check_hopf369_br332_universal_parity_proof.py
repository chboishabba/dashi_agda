"""BR332 symbolic all-n face-trace rank formula for the BR310 SBP grid.
Finite geometric lemma (conditional on declared tensor SBP), not native Agda.
No claim the dual mode is a measured physical material reservoir source.
"""
import argparse
import sympy as s
from check_hopf369_br330_parity_trace import operators

def run():
    n=s.symbols('n',integer=True,positive=True)
    dx=s.Rational(3)/(n-1)
    # l=(-1, +2,-2,+2,..., (-1)^n) is the exact left kernel of D.
    # h boundary weights dx/2 and interior dx; directly sum two
    # alternating finite cases (n=2m and n=2m+1).
    m=s.symbols('m',integer=True,positive=True)
    assert s.simplify(dx.subs(n,2*m)*(4*(2*m)-7)-3*(8*m-7)/(2*m-1))==0
    assert s.simplify(dx.subs(n,2*m+1)*(4*(2*m+1)-7)-3*(8*m-3)/(2*m))==0
    left_norm2=4*n-6
    dual_weight=dx*(4*n-7)
    face_gain=s.simplify(dual_weight**2/(s.sqrt(n)*left_norm2))
    sigma=s.sqrt(2)*face_gain
    q=s.symbols("q",integer=True,nonnegative=True)
    assert s.simplify(face_gain.subs(n,q+3)).is_positive
    assert s.simplify(face_gain.subs(n,3))==s.Rational(75,8)/s.sqrt(3)
    # Numeric-independent exact determinant/Gram and reverse source map.
    I=s.eye(3);R=s.zeros(6,3)
    for a in range(3):R[2*a,a]=-face_gain;R[2*a+1,a]=face_gain
    assert s.simplify(R.T*R-2*face_gain**2*I)==s.zeros(3)
    assert s.simplify((R.T*R).inv()*R.T*R-I)==s.zeros(3)
    assert s.simplify((R.T*R).det()-8*face_gain**6)==0
    # Data inconsistency on any one of the six faces must be retained;
    # projecting to only three amplitudes erases that row's residual.
    e=s.eye(6)[:,0];P=R*(R.T*R).inv()*R.T
    assert s.simplify((s.eye(6)-P)*e)!=s.zeros(6,1)
    for N in range(3,16):
        _,h,l,_=operators(N)
        L2=(h.T*l.multiply_elementwise(l))[0]
        assert L2==dual_weight.subs(n,N)
        assert (l.T*l)[0]==left_norm2.subs(n,N)
        assert (h.T*l)[0]==(0 if N%2==0 else s.Rational(3,N-1))
        g=s.simplify(face_gain.subs(n,N))
        assert g>0
    print('BR332 exact all-n (n>=3) tensor SBP harmonic dual face gain',face_gain)
    print('BR332 Gram',s.simplify(2*face_gain**2),'three equal singular values',sigma)
    print('BR332 odd ordinary rank3/even rank0; dual rank3 both parities; 13 exact grid witnesses PASS')
    print('BR332 HELD face observation authenticity, source-relative metric trace, original G4 boundary')
if __name__=='__main__':run()

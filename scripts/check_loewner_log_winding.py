"""JMD/DASHI exact lifted argument multiplication over algebraic numbers.
Principal argument convention (-pi,pi]. No logarithm interval required.
The caller supplies its original exact algebraic simplifier and sign oracle.
"""
import sympy as S


def principal_sign(z, simplify, sign):
    a,b=z.as_real_imag()
    sy=sign(simplify(b))
    if sy:return sy
    sx=sign(simplify(a))
    if sx==0:raise ValueError('zero argument')
    return 1 if sx<0 else 0


def multiply(a,b,simplify,sign):
    x,k=a;y,l=b
    z=simplify(x*y)
    sx,sy=principal_sign(x,simplify,sign),principal_sign(y,simplify,sign)
    jump=0
    if sx==sy and sx:
        sz=principal_sign(z,simplify,sign)
        if sx>0 and sz<=0:jump=1
        if sx<0 and sz>=0:jump=-1
    return z,k+l+jump


def power(z,n,simplify,sign):
    if not isinstance(n,int):raise ValueError('integer exponent required')
    z=simplify(S.sympify(z));principal_sign(z,simplify,sign)
    base=(z,0)
    if n<0:
        # Arg(1/z)=-Arg(z), except on the negative real branch cut.
        on_cut=sign(simplify(S.im(z)))==0 and sign(simplify(S.re(z)))<0
        base=(simplify(1/z),-int(on_cut));n=-n
    acc=(S.S.One,0)
    while n:
        if n&1:acc=multiply(acc,base,simplify,sign)
        n//=2
        if n:base=multiply(base,base,simplify,sign)
    return acc


def lifted_product(terms,simplify,sign):
    """Return (product,k), with sum n*Arg(z)=Arg(product)+2*pi*k."""
    acc=(S.S.One,0)
    for n,z in terms:
        acc=multiply(acc,power(z,n,simplify,sign),simplify,sign)
    return acc


def phase_zero(terms,simplify,sign):
    p,k=lifted_product(terms,simplify,sign)
    return k==0 and principal_sign(p,simplify,sign)==0


def main():
    # Exact restricted sign oracle for these explicitly simplified fixtures.
    # Production uses the existing general algebraic sign/embedding owner.
    def sign(x):
        if x.is_zero:return 0
        if x.is_positive:return 1
        if x.is_negative:return -1
        raise ValueError('fixture sign not established')
    simp=S.simplify
    I=S.I
    # All pairs of eighth roots: expected lifted sum from signed phase index.
    roots=[simp(S.exp(I*S.pi*k/4).expand(complex=True)) for k in range(-3,5)]
    for a in range(-3,5):
        for b in range(-3,5):
            p,k=multiply((roots[a+3],0),(roots[b+3],0),simp,sign)
            c=(a+b+3)%8-3
            assert simp(p-roots[c+3])==0 and k==(a+b-c)//8
    for a in range(-3,5):
        for n in range(-12,13):
            p,k=power(roots[a+3],n,simp,sign)
            c=(a*n+3)%8-3
            assert simp(p-roots[c+3])==0 and k==(a*n-c)//8
    assert phase_zero([(1,-1),(-1,-1)],simp,sign)
    assert not phase_zero([(2,-1)],simp,sign)
    assert not phase_zero([(-2,-1)],simp,sign)
    assert phase_zero([(1,2+I),(1,2-I)],simp,sign)
    assert not phase_zero([(1,2+I),(1,3-I)],simp,sign)
    # Actual right-half-plane factors can wind despite product relation 1.
    a=(S.sqrt(3)+I)/2;b=(S.sqrt(6)+S.sqrt(2)+I*(S.sqrt(6)-S.sqrt(2)))/4
    # The two conjugate pairs carry arguments +/-pi/6 and +/-pi/12.
    p,k=lifted_product([(5,a),(-5,S.conjugate(a)),(2,b),(-2,S.conjugate(b))],simp,sign)
    assert simp(p-1)==0 and k==1
    assert not phase_zero([(5,a),(-5,S.conjugate(a)),(2,b),(-2,S.conjugate(b))],simp,sign)
    print('PASS 64 branch products; 200 signed powers; 5 phase controls; nonzero winding with algebraic product 1')


if __name__=='__main__':main()

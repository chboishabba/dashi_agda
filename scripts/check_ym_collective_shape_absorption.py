"""Exact algebra and finite controls for the strong-score absorption.
The finite weighted projection controls are not Wilson equilibrium samples.
"""
from fractions import Fraction as F
from random import Random
import sympy as S


def run():
    checks = 0

    def ck(x):
        nonlocal checks
        assert x, checks
        checks += 1

    s, b, a, c = S.symbols('s b a c', positive=True)
    B = 4*s + 2*b
    t = 4*s*a + 2*b*c
    X = lambda f: S.diff(f, s) - 4/B*(s*S.diff(f,s)+b*S.diff(f,b))
    ck(S.simplify(X(B)) == 0)
    ck(S.simplify(X(t) - 8*b*(a-c)/B) == 0)
    jac = S.Matrix([t, X(t)]).jacobian([a,c]).det()
    ck(S.simplify(jac + 8*b) == 0)
    d, ds, M, Mp, M2, U = S.symbols('d ds M Mp M2 U')
    # Taylor expansion in strength defect: m(t)=M-Mp*d+M2.
    full = U + 4*M - (4-ds)*(M-Mp*d+M2)
    main = U + M*ds + 4*Mp*d
    ck(S.expand(full-main+Mp*d*ds+(4-ds)*M2) == 0)
    # Literal six unit quaternions with canceling imaginary parts.
    for aa,cc in [(F(99,100), F(98,100)), (F(999,1000), F(997,1000)),
                  (F(98,100), F(99,100)), (F(1),F(1))]:
        a0,c0 = S.Rational(aa),S.Rational(cc)
        vs = [S.Matrix([a0,sg*S.sqrt(1-a0*a0),0,0]) for sg in [1,-1,1,-1]]
        vs += [S.Matrix([c0,sg*S.sqrt(1-c0*c0),0,0]) for sg in [1,-1]]
        ck(all(S.simplify(v.dot(v)-1)==0 for v in vs))
        w=sum(vs[:4],S.zeros(4,1)); u=sum(vs[4:],S.zeros(4,1))
        ck(w==S.Matrix([4*a0,0,0,0])); ck(u==S.Matrix([2*c0,0,0,0]))
    rng=Random(408)
    for _ in range(512):
        ss,bb=F(rng.randint(1,12)),F(rng.randint(1,12))
        aa,cc=F(rng.randint(90,100),100),F(rng.randint(90,100),100)
        B0=4*ss+2*bb; t0=4*ss*aa+2*bb*cc
        C=4*aa-4*t0/B0
        ck(C==8*bb*(aa-cc)/B0)
        dd=B0-t0; dd_s=4*(1-aa)
        ck(dd>=0 and dd_s>=0)
        # Any increasing response on this interval; not a claim about Bessel integrals.
        def m(z): return z/(1+z)
        gap=4*m(B0)-4*aa*m(t0)
        ck(gap==m(t0)*dd_s+4*(m(B0)-m(t0)))
        ck(gap>=0)
        ck(m(t0)*C==m(B0)*C+(m(t0)-m(B0))*C)
        # Exact signed covariance, arbitrary finite positive weights and no independence.
        # Two fixed-t slices, two shape values, two untouched-score values.
        rows=[]
        for t1 in [F(9,10)*B0,F(19,20)*B0]:
            for v in [F(1,100),F(2,100)]:
                for U0 in [F(1,7),F(2,7)]:
                    # Retained spatial deficit: U + 4m(B) -(4-d_s)m(t).
                    # Distinct t and d_s model the independent open staple coordinates.
                    rows.append((U0,v,B0-t1,U0+4*m(B0)-(4-v)*m(t1),rng.randint(1,11)))
        # Orthogonal projection in a finite positive law using exact SymPy matrices.
        mat=S.Matrix([[1,*row[:3]] for row in rows]); y=S.Matrix([row[3] for row in rows])
        W=S.diag(*[row[4] for row in rows]); gram=mat.T*W*mat
        res=y-mat*gram.inv()*mat.T*W*y
        ck(mat.T*W*res==S.zeros(4,1))
        ck((res.T*W*y)[0]==(res.T*W*res)[0])
        ck((res.T*W*res)[0]>0)
    print(f'PASS: {checks} exact symbolic/rational assertions')


if __name__=='__main__':
    run()

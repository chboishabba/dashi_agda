from fractions import Fraction as Q
from itertools import product
import sympy as s
z=s.symbols('z'); a=s.symbols('a0:3'); b=s.symbols('b0:3')
red=lambda p:s.rem(s.expand(p),z*z+z+1,z).expand()
hat=lambda v,k:sum(v[j]*z**((-k*j)%3) for j in range(3))/3
A=[hat(a,k) for k in range(3)]; B=[hat(b,k) for k in range(3)]
assert red(sum(a[j]*b[j] for j in range(3))/3-sum(A[k]*B[(-k)%3] for k in range(3)))==0
assert red(A[1]*B[2]+A[2]*B[1]-sum((a[j]-A[0])*(b[j]-B[0]) for j in range(3))/3)==0
for k in range(3):
    assert red(hat(a[1:]+a[:1],k)-z**k*A[k])==0
    assert red(hat((a[0],a[2],a[1]),k)-A[(-k)%3])==0
assert [red(hat((0,z,z*z),k)) for k in range(3)]==[-s.Rational(1,3),s.Rational(2,3),-s.Rational(1,3)]
# weighted finite three-replica test, no independent factorization of marks.
count=0
for weights in ((1,1,1),(1,2,3),(5,2,1)):
    p=[Q(w,sum(weights)) for w in weights]
    for r in product((1,2,4),repeat=3):
        for m in product((-2,0,3),repeat=3):
            er=sum(p[i]*r[i] for i in range(3)); em=sum(p[i]*m[i] for i in range(3)); erm=sum(p[i]*r[i]*m[i] for i in range(3)); cov=erm-er*em
            phase=Q(0)
            for ix in product(range(3),repeat=3):
                rr=[r[i] for i in ix]; mm=[m[i] for i in ix]
                phase+=p[ix[0]]*p[ix[1]]*p[ix[2]]*(Q(sum(x*y for x,y in zip(rr,mm)),3)-Q(sum(rr)*sum(mm),9))
            assert phase==Q(2,3)*cov
            assert erm/er-em==Q(3,2)*phase/er
            count+=2
# actual fixed two-pivot Gaussian normalization: marginal precision 6-1/6, source xi/6.
xi=s.symbols('xi',real=True); H=s.Matrix([[6,-1],[-1,6]]); mean=H.inv()*s.Matrix([xi,0]); assert mean[1]==xi/35
assert s.expand(xi**2/3-xi*mean[1]/6)==23*xi**2/70
assert s.expand(23*xi**2/70-xi**2/3)==-xi**2/210
print(f'9 symbolic C3 identities; {count} rational normalization identities; 3 Gaussian Schur checks PASS')

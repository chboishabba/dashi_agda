"""TG110 finite controls. See Docs/physics/YMClayP408MatchedCurvature20261213.md.
No Wilson sampling or continuum estimates are inferred from these tests.
"""
from fractions import Fraction as Q
from math import prod, ceil, sin, pi, cos
from sympy import symbols, expand, diff
from check_ym_spatial_variation import covariance
from sympy import Matrix

def weights(nodes, target):
    return [prod(Q(target-z, y-z) for z in nodes if y != z) for y in nodes]

def stencil():
    shifts = [Q(2*r-1, 2) for r in range(1,33)]
    outer = weights(shifts, 0)
    for d in range(32):
        assert sum(w*y**d for w,y in zip(outer, shifts)) == (d == 0)
    for m in (2,5,9):
        for s in range(m):
            nodes = [m*j+s for j in range(1,33)]
            for y in (Q(-1,2), Q(0)):
                ws = weights(nodes, y)
                for d in range(32):
                    assert sum(w*z**d for w,z in zip(ws,nodes)) == y**d
                    if y:
                        assert sum(w*(-1-z)**d for w,z in zip(ws,nodes)) == y**d
    assert Q(-1)-0 != 0  # unshifted target would fail already at degree one
    assert 32*(1-Q(17,16)) == -2
    assert -8+4*Q(9,8)+Q(17,16) == -Q(39,16)
    assert -8+2*Q(9,8)+Q(17,16) < -Q(9,2)

def contact():
    x,r,b,a = symbols('x r b a')
    D = lambda f: b*diff(f,x)+a*diff(f,r)
    assert expand(D(D((x+r)**2))-2*(b+a)**2)==0
    # Gaussian score X=z, R=a*z+r, exterior arbitrary r.
    assert expand(((1+a)*x+r)**2 - (a*x+r)**2 - (1+2*a)*x**2 - 2*r*x)==0
    for i in range(-8,9):
        for j in range(-8,9):
            assert abs(i**3+j**3) <= abs(i+j)*(i*i+abs(i*j)+j*j)

def window():
    count=0
    for n in range(2,84,2):
        for k in range(n//2+1):
            h = n if not k else 1/sin(pi*k/n)
            for m in (1,2,5,13,32):
                l=min(m,ceil(h))
                # extreme rays of the symmetric decreasing cone
                for j in range(n//2+1):
                    spec=1+2*sum(cos(2*pi*k*t/n) for t in range(1,min(j+1,n//2)))
                    if j==n//2:
                        spec+=(-1)**k
                    t=min(j,l-1)
                    var=1+2*t-t*(t+1)/l
                    assert spec <= 6*h/l*var+1e-8
                    count+=1
    for slab in (True,False):
        c=covariance(Matrix([[4,1],[1,2]]), Matrix([[2,-1],[-1,3]]) if slab else [2,-1],12,slab,1)
        assert all(c[i]>=c[i+1]>=0 for i in range(6))
    return count

def separated():
    # Exact conditional independence after separating the interiors.
    for m in (2,4,8,16,32):
        eps=Q(1,m**4)
        for q in (Q(1,5),Q(1,2),Q(7,8)):
            joint=[(p*(1+x*z*eps)*(1+y*z*eps)/4,x,y,z)
                   for p,z in ((q,1),(1-q,-1)) for x in (-1,1) for y in (-1,1)]
            mean=(2*q-1)*eps
            assert sum(p*(x-mean)*(y-mean) for p,x,y,z in joint)==4*q*(1-q)*eps**2
        n=m**10
        assert n*eps**2/(1+n*eps**2)==Q(m*m,1+m*m)
        assert Q(m**4)*eps**2<=1

if __name__=='__main__':
    stencil()
    print('half-shift and scale checks PASS',flush=True)
    contact()
    separated()
    print('signed contact, separated interiors and coherent obstruction PASS',flush=True)
    print('window checks PASS',window())

if __name__=='__main__':
    near = 4*(Q(9,8)-1)
    far = 4*Q(17,8)-8
    assert near == far == Q(1,2)
    assert near-Q(17,8)+3*(Q(5,2)-Q(17,8)) == -Q(1,2)
    print('MC7 exponents PASS')

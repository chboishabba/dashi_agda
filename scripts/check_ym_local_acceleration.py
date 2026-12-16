"""DASHI TG145. Wilson action doi:10.1103/PhysRevD.10.2445.
Original three-slice paired substitution and fixed-clock checks, see
Docs/physics/YMClayP408LocalAcceleration20261214.md. Python + SymPy.
"""
from itertools import product
from sympy import Rational as R, Matrix, diag, zeros
from check_ym_joint_wilson import transfer, FLUX, LOOPS
from functools import reduce
from operator import mul

count = 0
def check(ok):
    global count
    assert ok
    count += 1

# Quaternion subgroup of SU(2), with exact Hamilton multiplication.
class Quat(tuple):
    def __mul__(self,other):
        a,b,c,d = self
        w,x,y,z = other
        return Quat((a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
                     a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w))
    def __sub__(self,other):
        return Quat(a-b for a,b in zip(self,other))
    @property
    def H(self):
        a,b,c,d = self
        return Quat((a,-b,-c,-d))

G = [Quat(s*int(k==l) for k in range(4)) for s in (1,-1) for l in range(4)]
i,j = G[1:3]
def W(g):
    return 2**(1+g[0])

def h(g):
    return (g*Quat((1,1,2,3)))[0]

one_way_fails = False
for x,y in product(G, repeat=2):
    totals = [0,0,0]
    wrong = 0
    for z in G:
        electric = W(x*z.H)*W(z*y.H)
        magnetic = W(z*i)*W(z*j)**2
        for a,b in ((x,y),(y,x)):
            t = a*z.H*b
            check(b*t.H*a == z)
            check(W(x*t.H)*W(t*y.H) == electric)
            mt = W(t*i)*W(t*j)**2
            delta = h(t)-h(z)
            mixed = h(x)+h(y)-h(z)-h(t)
            check(mixed == -h((a-z)*z.H*(b-z)))
            weight = electric*magnetic
            totals[0] += weight*(h(x)+h(y)-2*h(z))
            totals[1] += weight*mixed
            totals[2] -= weight*delta*R(mt-magnetic,mt+magnetic)
            if a==x and x!=y:
                wrong += weight*delta*R(2*mt,mt+magnetic)
    check(totals[0] == totals[1]+totals[2])
    if wrong:
        one_way_fails = True
check(one_way_fails)
print('Q8 sign and inverse controls', count, flush=True)

# Actual seven-link Wilson strip. Fix representatives on left. Right electric
# differences are summed by convolution over the intermediate seven signs.
edges = tuple(product((1,-1),repeat=7))
def flux(g):
    return reduce(mul,g[:4]), reduce(mul,g[3:])
def marks(g):
    p,q = flux(g)
    return (p,q,p*q)
def magnetic(g):
    return 4**flux(g).count(1)
def electric(g):
    return 9**g.count(1)
def times(a,b):
    return tuple(x*y for x,y in zip(a,b))
def setlink(z,e,value):
    return z[:e]+(value,)+z[e+1:]

K = transfer(3,2)
U = [zeros(4) for _ in LOOPS]
F = [zeros(4) for _ in LOOPS]
# Cache all possible single-link changes.
changes = {}
for z in edges:
    for e in range(7):
        t = setlink(z,e,-z[e])
        changes[z,e] = [(b-a, -(b-a)*R(magnetic(t)-magnetic(z),magnetic(t)+magnetic(z)))
                        for a,b in zip(marks(z),marks(t))]
for row,pair in enumerate(FLUX):
    x = next(g for g in edges if flux(g)==pair)
    for z in edges:
        left = electric(times(x,z))*magnetic(z)*2**pair.count(1)
        for y in edges:
            col = FLUX.index(flux(y))
            weight = left*electric(times(z,y))*2**flux(y).count(1)
            step = [a+c-2*b for a,b,c in zip(marks(x),marks(z),marks(y))]
            force = [0]*3
            for e in range(7):
                if x[e]*y[e] == -1:
                    for k,(d,f) in enumerate(changes[z,e]):
                        step[k] -= d
                        force[k] += f
            for k in range(3):
                U[k][row,col] += weight*step[k]
                F[k][row,col] += weight*force[k]
    print('strip row',row,flush=True)
# Remove all commuting symmetric directions when K has simple spectrum.
basis = Matrix.hstack(*[(K**a).reshape(16,1) for a in range(4)])
check(basis.rank()==4)
def clean(M):
    return M-(basis*((basis.T*basis).inv()*(basis.T*M.reshape(16,1)))).reshape(4,4)

for k,loop in enumerate(LOOPS):
    H = diag(*loop)
    check(U[k]+F[k] == K**2*H+H*K**2-2*K*H*K)
    check(U[k]==U[k].T and F[k]==F[k].T)
    for a,c in ((0,0),(1,2),(4,4)):
        u,f = (K**a*A*K**c for A in (U[k],F[k]))
        cross = (u.T*f).trace()
        check(((u+f).T*(u+f)).trace()==(u.T*u+f.T*f).trace()+2*cross)
        raw = 2*cross/(u.T*u+f.T*f).trace()
        uc,fc = (K**a*clean(A)*K**c for A in (U[k],F[k]))
        check(uc+fc==u+f)
        cooked = 2*(uc.T*fc).trace()/(uc.T*uc+fc.T*fc).trace()
        check(raw<=cooked)
        if a==4:
            check(1+raw<R(1,500000))
        print('mark, pads, fraction before/after', k,a,c,float(1+raw),float(1+cooked))
for a,c in ((0,0),(1,2),(4,4)):
    def columns(terms):
        return Matrix.hstack(*[(K**a*clean(A)*K**c).reshape(16,1) for A in terms])
    B,C = columns(U),columns(F)
    cross = B.T*C+C.T*B
    check(cross[:2,:2].is_positive_definite and cross.det()<0)
    witness = (-cross[:2,:2].inv()*cross[:2,2]).col_join(Matrix([1]))
    check((witness.T*cross*witness)[0]<0)
    print('negative direction',a,c,list(map(float,witness)),flush=True)
print('strip checkpoint', count, flush=True)
for b in range(2,34,2):
    for n in range(1,101):
        r = R(n,100) # exp(-|log ratio|)
        s = (r**(-b//2)-r**(b//2))/2
        t = (1/r-r)/2
        D,E,V,A = 4*s*s,16*s**4,t*t,(1/r+r-2)**2
        check(0<=D-b*b*V<=E/12)
        check(b**4*A<=E)
        if r**b>=R(1,2):
            check(E<=R(81,64)*b**4*A)

# Coefficient proof for s^2-s^4/3 <= x^2 with s=sinh(x).
for n in range(1,50):
    check((16*4**n-16**n) == (48 if n==1 else 0) if n<=2 else 16*4**n-16**n<0)
print('PASS',count)

"""Exact finite P.17 controls, not continuous Wilson or proof-kernel acceptance."""
from fractions import Fraction as Q
from itertools import product
from random import Random

checks = 0

def check(p):
    global checks
    assert p
    checks += 1

# Gaussian-integer readout: full signed cover coordinates and powers.
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def mul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def star(a): return (a[0], -a[1])
def prod(xs):
    r = (1, 0)
    for x in xs: r = mul(r, x)
    return r

def power(x, k): return prod([x]*k)
def place(side, anchor, offset, axis):
    x = list(anchor)
    for j, sign in offset:
        x[j] = (x[j] + sign) % side
    return tuple(x), axis

def entry(bond, row, col):
    x, axis = bond
    return (sum((i+1)*v for i,v in enumerate(x))+axis+row,
            x[0]-x[3]+2*col-row)

rng = Random(17)
for side in (4, 6, 10, 12):
    for trial in range(256):
        anchor = tuple(rng.randrange(side) for _ in range(4))
        terms = []
        for _ in range(3):
            c = (rng.randrange(-2,3), rng.randrange(-2,3))
            factors = []
            for _ in range(3):
                offsets = [rng.randrange(-side-1,side+2) for _ in range(4)]
                word = [(j, 1 if v>=0 else -1) for j,v in enumerate(offsets) for _ in range(abs(v))]
                rng.shuffle(word)
                axis,row,col,conj,k = (rng.randrange(4),rng.randrange(2),rng.randrange(2),rng.randrange(2),rng.randrange(4))
                native = place(side,anchor,word,axis)
                donor = (tuple((x+v)%side for x,v in zip(anchor,offsets)),axis)
                check(native == donor)
                z = entry(native,row,col)
                if conj: z = star(z)
                factors.append((z,k))
            terms.append((c,factors))
        direct = (0,0)
        expanded = (0,0)
        for c, factors in terms:
            direct = add(direct,mul(c,prod(power(z,k) for z,k in factors)))
            expanded = add(expanded,mul(c,prod(z for z,k in factors for _ in range(k))))
        scale = (2,-1)
        check(mul(scale,direct)==mul(scale,expanded))

# Exact periodic two-copy odd-sector trace. Transfer is diagonal in its
# eigenbasis, marks may be arbitrary real matrices in that basis.
def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def diag(xs): return [[x if i==j else Q(0) for j in range(len(xs))] for i,x in enumerate(xs)]
def kron(a,b): return [[a[i][j]*b[k][l] for j in range(len(a)) for l in range(len(b))] for i in range(len(a)) for k in range(len(b))]
def sub(a,b): return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]

for lam in ([Q(1),Q(1,2),Q(1,4)], [Q(1),Q(1),Q(1,3)], [Q(1),Q(9,10),Q(0)]):
    n=len(lam); pairs=list(product(range(n),repeat=2)); d=n*n
    sp=[lam[i]*lam[j] for i,j in pairs]
    # swap projectors, with exact rational normalization
    plus=[[Q(int(a==b)+int(a==b[::-1]),2) for b in pairs] for a in pairs]
    minus=[[Q(int(a==b)-int(a==b[::-1]),2) for b in pairs] for a in pairs]
    for _ in range(12):
        a=[[Q(rng.randrange(-3,4)) for _ in range(n)] for _ in range(n)]
        b=[[Q(rng.randrange(-3,4)) for _ in range(n)] for _ in range(n)]
        f,g=2,3
        af,bg=diag([x**f for x in lam]),diag([x**g for x in lam])
        da,db=sub(kron(a,af),kron(af,a)),sub(kron(b,bg),kron(bg,b))
        check(all(x==0 for row in matmul(matmul(plus,da),plus) for x in row))
        check(all(x==0 for row in matmul(matmul(minus,da),minus) for x in row))
        for r,s in ((1,2),(3,1),(2,2)):
            pr,ps=diag([x**r for x in lam]),diag([x**s for x in lam])
            z=sum(x**(f+g+r+s) for x in lam)
            ef=tr(matmul(a,diag([x**(g+r+s) for x in lam])))
            eg=tr(matmul(b,diag([x**(f+r+s) for x in lam])))
            efg=tr(matmul(matmul(matmul(a,pr),b),ps))
            sr,ss=diag([x**r for x in sp]),diag([x**s for x in sp])
            whole=matmul(matmul(matmul(da,sr),db),ss)
            check(tr(whole)==2*(z*efg-ef*eg))
            check(tr(matmul(plus,whole))+tr(matmul(minus,whole))==tr(whole))
            # Gapless/degenerate control: odd spectrum contains lambda_0*lambda_1.
            check(max(lam[i]*lam[j] for i in range(n) for j in range(i+1,n))==lam[1])
print(f'{checks} exact finite assertions PASS')

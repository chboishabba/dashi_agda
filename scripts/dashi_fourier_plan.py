"""Costed reference plan compiler for cyclic exact transforms.

Cold cost model counts modular multiply/add, including convolution kernel work,
normalization, and conservative element-movement estimates. Not GPU timings.
Reuse original cyclic/CRT/Rader/CZT contracts; no replacement of tensor owner.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import gcd
from dashi_extension_fourier_reference import check_root, prime_factors, direct
from dashi_fourier_scalar import centered_crt, carry_unsigned

@dataclass(frozen=True)
class Cost:
    mul: int=0
    add: int=0
    move: int=0
    def __add__(self,b):
        return Cost(self.mul+b.mul,self.add+b.add,self.move+b.move)
    def scale(self,n):
        return Cost(self.mul*n,self.add*n,self.move*n)
    def score(self,w):
        return sum(a*b for a,b in zip((self.mul,self.add,self.move),w))

@dataclass(frozen=True)
class Plan:
    n: int
    kind: str
    cost: Cost
    children: tuple=()
    aux: int=0

class Compiler:
    def __init__(self,q,g,weights=(1,1,1),max_pad=4096):
        if len(weights)!=3 or any(w<0 for w in weights) or not any(weights):
            raise ValueError("invalid cost weights")
        check_root(g,q-1,q)
        self.q=q; self.g=g; self.weights=tuple(weights); self.max_pad=max_pad

    def root(self,n):
        if n<1 or (self.q-1)%n:
            raise ValueError("unsupported root order")
        return pow(self.g,(self.q-1)//n,self.q)

    @lru_cache(maxsize=None)
    def compile(self,n,allow_prime=True):
        self.root(n)
        if n==1:
            return Plan(n,"identity",Cost())
        candidates=[Plan(n,"direct",Cost(n*n,n*(n-1),2*n))]
        for a in range(2,n):
            if n%a:
                continue
            b=n//a
            x=self.compile(a,allow_prime); y=self.compile(b,allow_prime)
            sub=x.cost.scale(b)+y.cost.scale(a)
            candidates.append(Plan(n,"ct",sub+Cost(n,0,4*n),(x,y)))
            if gcd(a,b)==1:
                candidates.append(Plan(n,"crt",sub+Cost(0,0,4*n),(x,y)))
        if allow_prime and n>2 and prime_factors(n)==[n]:
            if (self.q-1)%(n-1)==0:
                c=self.compile(n-1,False)
                candidates.append(Plan(n,"rader",c.cost.scale(3)+Cost(2*(n-1),2*n-2,8*n),(c,)))
            # A padded convolution is compiled without prime-convolution rewrites,
            # making recursion strictly well-founded even when padding grows.
            if (self.q-1)%(2*n)==0:
                for L in range(2*n-1,min(self.max_pad,4*n)+1):
                    if (self.q-1)%L==0:
                        c=self.compile(L,False)
                        candidates.append(Plan(n,"bluestein",c.cost.scale(3)+Cost(2*L+2*n,0,8*L),(c,),L))
        return min(candidates,key=lambda p:(p.cost.score(self.weights),p.kind,tuple(c.n for c in p.children)))

    def execute(self,p,x,z=None):
        if len(x)!=p.n:
            raise ValueError("plan shape mismatch")
        z=self.root(p.n) if z is None else z
        check_root(z,p.n,self.q)
        return self._run(p,[a%self.q for a in x],z)

    def _conv(self,p,a,b):
        q=self.q; z=self.root(p.n)
        u=self._run(p,a,z); v=self._run(p,b,z)
        return [t*pow(p.n,-1,q)%q for t in self._run(p,[s*t%q for s,t in zip(u,v)],pow(z,-1,q))]

    def _run(self,p,x,z):
        n=p.n; q=self.q
        if p.kind=="identity":
            return x
        if p.kind=="direct":
            return direct(x,z,q)
        if p.kind in ("ct","crt"):
            a,b=p.children; m=a.n; l=b.n
            if p.kind=="ct":
                rows=[self._run(a,[x[j+l*i] for i in range(m)],pow(z,l,q)) for j in range(l)]
                out=[0]*n
                for r in range(m):
                    v=self._run(b,[rows[j][r]*pow(z,r*j,q)%q for j in range(l)],pow(z,m,q))
                    out[r::m]=v
                return out
            em=l*pow(l,-1,m); en=m*pow(m,-1,l)
            idx=lambda i,j:(i*em+j*en)%n
            rows=[self._run(b,[x[idx(i,j)] for j in range(l)],pow(z,en,q)) for i in range(m)]
            out=[0]*n
            for j in range(l):
                for i,v in enumerate(self._run(a,[row[j] for row in rows],pow(z,em,q))):
                    out[idx(i,j)]=v
            return out
        if p.kind=="rader":
            g=next(g for g in range(2,n) if all(pow(g,(n-1)//r,n)!=1 for r in prime_factors(n-1)))
            orbit=[pow(g,j,n) for j in range(n-1)]
            a=[x[orbit[-j%(n-1)]] for j in range(n-1)]
            b=[pow(z,k,q) for k in orbit]
            out=[sum(x)%q]+[0]*(n-1)
            for k,v in zip(orbit,self._conv(p.children[0],a,b)):
                out[k]=(x[0]+v)%q
            return out
        if p.kind=="bluestein":
            L=p.aux
            # Find a square root of the *supplied* z in the order-2n subgroup.
            h=self.root(2*n)
            w=next((pow(h,j,q) for j in range(2*n) if pow(h,2*j,q)==z),None)
            if w is None:
                raise ValueError("missing chirp lift")
            a=[x[j]*pow(w,j*j,q)%q for j in range(n)]+[0]*(L-n)
            b=[0]*L
            for j in range(1-n,n):
                b[j%L]=pow(w,-j*j,q)
            return [pow(w,k*k,q)*v%q for k,v in enumerate(self._conv(p.children[0],a,b)[:n])]
        raise ValueError("unknown plan node")

    def inverse(self,p,x):
        q=self.q
        return [v*pow(p.n,-1,q)%q for v in self.execute(p,x,pow(self.root(p.n),-1,q))]

def integer_convolution(a,b,L,fields):
    """Exact signed linear product. Fields are (prime, primitive generator)."""
    if not a or not b or L<len(a)+len(b)-1:
        raise ValueError("insufficient linear padding")
    bound=min(len(a),len(b))*max(map(abs,a))*max(map(abs,b))
    moduli=[q for q,g in fields]
    from math import prod
    if len(set(moduli))!=len(moduli) or prod(moduli)<=2*bound:
        raise ValueError("insufficient independent modulus range")
    rows=[]
    for q,g in fields:
        c=Compiler(q,g); p=c.compile(L)
        rows.append(c._conv(p,[v%q for v in a]+[0]*(L-len(a)),[v%q for v in b]+[0]*(L-len(b))))
    return [centered_crt([row[k] for row in rows],moduli,bound) for k in range(len(a)+len(b)-1)]

def multiply_digits(a,b,base,L,fields):
    if base<2 or any(not 0<=x<base for x in list(a)+list(b)):
        raise ValueError("invalid digit carrier")
    return carry_unsigned(integer_convolution(a,b,L,fields),base)

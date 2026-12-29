"""Exact scalar phase addresses, cyclotomic basis and signed CRT reconstruction.

The phase address is not an amplitude; no floating-point unit-cost claim.
Prime-power basis: Z[z]/Phi_(p^d)(z), inherited Eisenstein at p=3,d=1.
"""
from dataclasses import dataclass
from math import gcd, lcm
from dashi_extension_fourier_reference import prime_factors, check_root

@dataclass(frozen=True)
class Phase:
    order: int
    exponent: int
    def __post_init__(self):
        if self.order < 1:
            raise ValueError("positive order required")
        e = self.exponent % self.order
        g = gcd(e,self.order)
        object.__setattr__(self,"order",self.order//g)
        object.__setattr__(self,"exponent",e//g)
    def __mul__(self, other):
        n=lcm(self.order,other.order)
        return Phase(n,self.exponent*(n//self.order)+other.exponent*(n//other.order))
    def inverse(self):
        return Phase(self.order,-self.exponent)
    def modular(self,g,q):
        if (q-1)%self.order:
            raise ValueError("phase not in scalar field")
        z=pow(g,(q-1)//self.order,q)
        check_root(z,self.order,q)
        return pow(z,self.exponent,q)

def root_shift(coeff,p,d,e):
    """Exact multiply by z^e in the canonical prime-power power basis.

    z^(p^d)=1 and z^((p-1)p^(d-1)+j)=-sum_(t=0)^(p-2) z^(t*p^(d-1)+j).
    No dense matrix. This is O(phi(p^d)) storage/work, not scalar O(1).
    """
    if d<1 or p<2 or prime_factors(p)!=[p]:
        raise ValueError("prime power required")
    m=p**(d-1); n=p*m; degree=(p-1)*m
    if len(coeff)!=degree:
        raise ValueError("wrong cyclotomic basis length")
    out=[0]*degree
    for j,a in enumerate(coeff):
        k=(j+e)%n
        if k<degree:
            out[k]+=a
        else:
            for t in range(p-1):
                out[t*m+k% m]-=a
    return out

def chirp_exponents(order,start,count):
    """Independently addressable exact quadratic phase recurrence."""
    if order<1 or start<0 or count<0:
        raise ValueError("invalid phase interval")
    c=start*start%order; delta=(2*start+1)%order
    for _ in range(count):
        yield c
        c=(c+delta)%order
        delta=(delta+2)%order

def centered_crt(residues,moduli,bound):
    """Unique signed lift given |coefficient|<=bound and product>2*bound."""
    if len(residues)!=len(moduli) or not moduli or bound<0:
        raise ValueError("invalid CRT receipt")
    x=0; m=1
    for r,q in zip(residues,moduli):
        if q<2 or gcd(m,q)!=1 or not 0<=r<q:
            raise ValueError("invalid residue or noncoprime modulus")
        x+=m*((r-x)*pow(m,-1,q)%q)
        m*=q
    if m<=2*bound:
        raise ValueError("insufficient reconstruction range")
    if 2*x>m:
        x-=m
    if abs(x)>bound:
        raise ValueError("coefficient exceeds certified bound")
    return x

def carry_unsigned(coeff,base):
    """Exact nonnegative digit normalization; signed products use sign separately."""
    if base<2 or any(c<0 for c in coeff):
        raise ValueError("unsigned carry contract")
    out=[]; carry=0
    for c in coeff:
        carry,digit=divmod(c+carry,base)
        out.append(digit)
    while carry:
        carry,digit=divmod(carry,base)
        out.append(digit)
    while len(out)>1 and out[-1]==0:
        out.pop()
    return out or [0]

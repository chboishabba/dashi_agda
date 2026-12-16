"""DASHI arithmetic pants/C3 integration; classical CRT, Euclidean lattices,
Pasten arithmetic derivatives, Buium p-derivations. Not a proof of ABC.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod
from sympy import factorint, __version__

@lru_cache(None)
def data(n):
    f={int(p):int(e) for p,e in factorint(n).items()}
    return f,prod(f),gcd(*(n*e//p for p,e in f.items()))

def lift(a,b,k):
    c=a+b; ra,rb,rc=[data(n)[1] for n in (a,b,c)]; R=ra*rb*rc
    A=(-k*c*pow(R//ra,-1,ra))%ra if ra>1 else 0
    x=F(A,ra); y=x+F(k*c,R); z=x+F(k*b,R)
    assert all((t*r).denominator==1 for t,r in zip((x,y,z),(ra,rb,rc)))
    assert a*x+b*y==c*z
    assert (x-z,y-z)==(F(-k*b,R),F(k*a,R))
    return x,y,z

def main():
    count=local=0; peak=(F(0),None); max_index=0
    for c in range(3,181):
        for a in range(1,c):
            b=c-a
            if gcd(a,b)!=1: continue
            fs,rs,gs=zip(*(data(n) for n in (a,b,c))); R=prod(rs)
            x,y,z=lift(a,b,1)
            assert gcd(a*a+a*b+b*b,R)==1
            assert (x-z)**2-(x-z)*(y-z)+(y-z)**2==F(a*a+a*b+b*b,R*R)
            ga,gb,gc=gs; G=gcd(c*ga*gb,b*ga*gc,a*gb*gc)//gcd(*gs)
            I=F(G*R,a*b*c); assert I.denominator==1 and I>=1
            max_index=max(max_index,int(I))
            # Fixed Buium residues on the original three logarithmic legs.
            k=0
            for i,f in enumerate(fs):
                for p in f:
                    r=R//p
                    s=(-r*pow(c,-1,p) if i==0 else r*pow(c,-1,p) if i==1 else r*pow(b,-1,p))%p
                    k+=s*r*pow(r,-1,p)
                    local+=1
            k%=R; assert gcd(k,R)==1
            if 2*k>R: k-=R
            t=lift(a,b,k)
            for i,f in enumerate(fs):
                for p in f:
                    for j,v in enumerate(t):
                        u=p*v; assert u.denominator%p!=0
                        assert (u.numerator*pow(u.denominator,-1,p))%p==int(i==j)
            ratio=F(abs(k),R)
            if ratio>peak[0]: peak=(ratio,(a,b,c,R,k))
            count+=1
    print('SymPy',__version__,'primitive triples',count,'active CRT constraints',local,'max Pasten index',max_index)
    print('largest tested fixed-residue |k|/R',peak)
    for a,b in [(1,8),(3,125),(5,27),(32,49),(5,6)]:
        R=prod(data(n)[1] for n in (a,b,a+b)); print(a,b,a+b,'R',R,'primitive jet',lift(a,b,1))
if __name__=='__main__':main()

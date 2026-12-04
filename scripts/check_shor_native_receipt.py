"""Independent receiver of actual Agda native export. No fixture generator.
Only fixed public acceptance cases; verifies polynomial equalities over QQ.
This is not Lean kernel acceptance or a cryptographic resource benchmark.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from sympy import Poly, QQ, Symbol, cyclotomic_poly

X=Symbol("X")
CASES={(2,4,2),(4,6,2),(8,6,2)}
MAX_BYTES=16*1024*1024
MAX_COEFFS=4096

def require(ok,where):
    if not ok:raise ValueError(where)

def unique_object(pairs):
    obj={}
    for k,v in pairs:
        require(k not in obj,"duplicate JSON key")
        obj[k]=v
    return obj

def integer(v,where):
    require(type(v) is int,where)
    return v

def coefficient(v):
    require(type(v) is list and len(v)==2,"rational pair")
    n,d=(integer(x,"integer coefficient") for x in v)
    require(d>0 and gcd(abs(n),d)==1,"noncanonical rational")
    require(max(abs(n).bit_length(),d.bit_length())<=4096,"coefficient size")
    return Fraction(n,d)

def polynomial(v,canonical=False):
    require(type(v) is list and len(v)<=MAX_COEFFS,"polynomial shape")
    a=[coefficient(c) for c in v]
    if canonical:require(not a or a[0]!=0,"noncanonical leading zero")
    return Poly.from_list(a or [0],X,domain=QQ)

def table(v,q,w,canonical=False):
    require(type(v) is list and len(v)==q,"table height")
    require(all(type(row) is list and len(row)==w for row in v),"table width")
    return [[polynomial(p,canonical) for p in row] for row in v]

def receive(obj):
    require(type(obj) is dict and set(obj)==
            {"schema","base","dimensions","scalars","tables","oracle"},"schema fields")
    require(obj["schema"]=="dashi-shor-native-v1","schema version")
    dims=obj["dimensions"]
    require(type(dims) is list and len(dims)==2,"dimensions")
    q,w=(integer(x,"dimension") for x in dims)
    base=integer(obj["base"],"base")
    key=(q,w,base)
    require(key in CASES,"public fixture scope")
    require(type(obj["scalars"]) is list and len(obj["scalars"])==6,"scalar count")
    require(type(obj["tables"]) is list and len(obj["tables"])==8,"table count")
    p,a,b,bred,aq,bq=[polynomial(v,i<4) for i,v in enumerate(obj["scalars"])]
    T,U,O,F,pr,pq,fr,fq=[table(v,q,w,i<4) for i,v in enumerate(obj["tables"])]
    one=Poly(1,X,domain=QQ);zero=Poly(0,X,domain=QQ)
    require(p==Poly(cyclotomic_poly(4*q,X),X,domain=QQ),"canonical conductor modulus")
    require(b==Poly(Fraction(1,q),X,domain=QQ),"literal reciprocal dimension")
    require(a*a==bred+p*aq and b==bred+p*bq,"normalization quotient identities")
    require(a.degree()<p.degree() and bred.degree()<p.degree(),"reduced scalar degree")
    # Positive branch independently from the binary scale on the
    # same enlarged root; zeta_8+zeta_8^-1 = sqrt(2)>0.
    M=4*q;e=q.bit_length()-1
    scale=Poly((X**(M//8)+X**(M-M//8))/2,X,domain=QQ)
    require(a==(scale**e).rem(p),"canonical positive dyadic scale")
    require(T==[[one if k==j==0 else zero for j in range(w)] for k in range(q)],
            "original clean pulse")
    chart=obj["oracle"]
    require(type(chart) is list and len(chart)==q,"oracle height")
    count=0
    for k,row in enumerate(chart):
        require(type(row) is list and len(row)==w,"oracle width")
        dst=1+pow(base,k,w-1)
        expected=list(range(w));expected[0],expected[dst]=expected[dst],expected[0]
        require([integer(x,"oracle index") for x in row]==expected,"literal row swap")
        require(O[k]==[U[k][j] for j in expected],"same oracle table")
        for j in range(w):
            for tab,raw,quot,out in ((T,pr,pq,U),(O,fr,fq,F)):
                expected_raw=sum((a*Poly(X**(4*k*x),X,domain=QQ)*tab[x][j]
                                  for x in range(q)),zero)
                require(raw[k][j]==expected_raw,"literal raw Fourier expression")
                require(raw[k][j]==out[k][j]+p*quot[k][j],"entry conservation")
                require(out[k][j].degree()<p.degree(),"reduced entry degree")
                count+=1
    # Independently evaluate algebraic total mass on the same final
    # lists, not merely the supplied normalized scalar.
    def star(poly):
        return sum((Poly(c*X**((-power[0])%M),X,domain=QQ)
                    for power,c in poly.terms()),zero).rem(p)
    total=sum(((star(c)*c).rem(p) for row in F for c in row),zero).rem(p)
    require(total==one,"same final table unit mass")
    return key,count

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt",type=Path)
    args=ap.parse_args()
    require(args.receipt.stat().st_size<=MAX_BYTES,"receipt size")
    raw=args.receipt.read_bytes()
    data=json.loads(raw,object_pairs_hook=unique_object,
                    parse_constant=lambda _: (_ for _ in ()).throw(ValueError("nonfinite")))
    require(type(data) is list and len(data)==len(CASES),"fixture count")
    seen=set();count=0
    for obj in data:
        key,n=receive(obj)
        require(key not in seen,"duplicate fixture")
        seen.add(key);count+=n
        print("verified actual native receipt",key,n,"forward entries",flush=True)
    require(seen==CASES,"fixture coverage")
    print("PASS native receipt polynomial conservation and chart",count,
          "entries sha256",sha256(raw).hexdigest(),flush=True)

if __name__=="__main__":main()

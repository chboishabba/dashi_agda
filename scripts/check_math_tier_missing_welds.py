#!/usr/bin/env python3
"""Independent finite checks for the math-tier weld; not kernel acceptance."""
import hashlib
import itertools
import sympy as S

def main():
    a,b,c,d,e,f,g,h,x,z,y,w,r,s,u,v = S.symbols("a b c d e f g h x z y w r s u v")
    p = [(a+d)*(e+h),(c+d)*e,a*(f-h),d*(g-e),(a+b)*h,(c-a)*(e+f),(b-d)*(g+h)]
    identities = [
        p[0]+p[3]-p[4]+p[6]-(a*e+b*g),
        p[2]+p[4]-(a*f+b*h),
        p[1]+p[3]-(c*e+d*g),
        p[0]-p[1]+p[2]+p[5]-(c*f+d*h),
        (a*d+b*c)-(a*d-b*c)-2*b*c,
        (a*d+b*c)+(a*d-b*c)-2*a*d,
        r*y+s*w-u*x-v*z-(y*(r-a*x-b*z)+w*(s-c*x-d*z)+x*(a*y+c*w-u)+z*(b*y+d*w-v)),
    ]
    assert all(S.expand(t)==0 for t in identities)
    print("polynomial identities: 7/7")
    for gu,gv,sign,l,rr in itertools.product((False,True),repeat=5):
        assert (((gu^sign^gv)^(gu^l))==(gv^rr)) == ((sign^l)==rr)
    print("binary gauge identities: 32/32")
    for l,rr in itertools.product((False,True),repeat=2):
        assert ((True^l)==rr)==(l^rr)
    print("MaxCut edge identities: 4/4")
    def search(n,f):
        if n==0:
            return f(())
        return search(n-1,lambda xs:f((False,)+xs)) or search(n-1,lambda xs:f((True,)+xs))
    count=0
    for n in range(4):
        assignments=list(itertools.product((False,True),repeat=n))
        for table in itertools.product((False,True),repeat=len(assignments)):
            assert search(n,lambda xs:table[assignments.index(xs)])==any(table)
            count+=1
    print(f"truth-table search: {count}/{count}")
    # NIST FIPS 180-4 / FIPS 202 public known-answer examples.
    cases=[
        (hashlib.sha256,b"","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (hashlib.sha256,b"abc","ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (hashlib.sha3_256,b"","a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
        (hashlib.sha3_256,b"abc","3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"),
    ]
    for alg,msg,expected in cases:
        assert alg(msg).hexdigest()==expected
    print("public hash known-answer tests: 4/4")

if __name__=="__main__":
    main()

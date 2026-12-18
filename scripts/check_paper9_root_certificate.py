"""Independent host arithmetic checks, not Agda kernel acceptance."""
from math import prod
from sympy import divisors, isprime, n_order
from paper9_root_certificate import FIELDS,MAX_N,catalog,orders,render

def main():
    entries=catalog()
    assert len(entries)==974
    for p in FIELDS:
        assert isprime(p)
        assert orders(p)==[int(n) for n in divisors(p-1) if n<=MAX_N]
    for c in entries:
        p,n,iv,w=c["field"],c["order"],c["inverse"],c["root"]
        assert prod(c["factors"])==n and all(isprime(q) for q in c["factors"])
        assert n_order(w,p)==n
        assert all(pow(w,m,p)==v!=1 for m,v in c["cofactors"])
        text=render(p,n,iv)
        assert text.count("C.P.excludeWords")==len(c["factors"])
        assert "exact = C.exactOrder" in text
    print(dict(certificates=len(entries),cofactors=sum(len(c["cofactors"]) for c in entries),
               kernel_checked=False))
if __name__=="__main__":main()

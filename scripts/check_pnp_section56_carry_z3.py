"""Matched wider Section56 multiplication decision baseline; reuse Section54 generator."""
import json
from check_pnp_section54_z3 import Z3, factor, fingerprint


def main():
    Z=Z3(); R=[]
    for w,N in [(6,143),(6,149),(7,221),(7,223),(8,437),(8,439)]:
        n,F=factor(w,N); q=Z.solve(n,F,500)
        truth=any(N%a==0 and 2<=N//a<1<<w for a in range(2,1<<w))
        assert q['status']=='unknown' or (q['status']=='sat')==truth
        if q['status']=='sat':
            x=int(q['witness']);m=(1<<w)-1;a,b=x&m,(x>>w)&m
            assert a*b==N and a>=2 and b>=2;q['factors']=[a,b]
        R.append(dict(w=w,N=N,n=n,m=len(F),fingerprint=fingerprint(n,F),expected='sat' if truth else 'unsat',z3=q))
    print(json.dumps(dict(z3=Z.version,timeout_ms=500,cases=R),indent=2))

if __name__=='__main__':main()

"""Johl Brown / DASHI. EP3 schedule -> existing fixed-width native consumer.
Reuse the original independent process verifier; no positive decision from EP.
Run with original compiled grh_ep_native_handoff executable.
"""
from dataclasses import replace
from fractions import Fraction as F
import sys
from grh_ep_weighted_interval import search, verify, iroot, power_budget
from check_grh_ep_native_handoff import run
from sympy import primerange


def main(binary):
    schedules=decisions=roots=controls=0
    for q,a,lo,cap in [(3,1,3,10**7),(7,3,100,10**8),(49,2,1000,10**10),
                       (121,7,500,10**12),(4097,1,4097,10**16),(49,2,2,10**10),
                       (3,1,2**60+17,2**60+10**15)]:
        r=search(q,a,lo,cap,3)
        assert r and r.count>=3 and verify(r,q,a,lo,r.hi) and r.hi<2**64
        s=F(0)
        for k in range(2,r.hi.bit_length()):
            l,h=iroot(lo,k),iroot(r.hi,k)
            assert l**k<=lo<(l+1)**k and h**k<=r.hi<(h+1)**k and l<=h
            s+=F(h-l,k);roots+=2
        assert s==r.power_budget==power_budget(lo,r.hi)
        for bad in (replace(r,count=r.count+1),replace(r,lo=lo+1),
                    replace(r,source='GRH-proved'),replace(r,power_budget=s-1)):
            assert not verify(bad,q,a,lo,r.hi);controls+=1
        for budget in (0,1,10000):
            status,ps,data=run(binary,r.q,r.a,r.lo,r.hi,3,budget)
            if budget==10000:
                assert status=='FOUND' and len(ps)==3 and not data['complete']
                decisions+=data['checked']
            else:
                assert status=='INCOMPLETE' and not data['complete']
                assert data['checked']==budget;controls+=1
        print(f'EP3 q={q} lo={lo} hi={r.hi} lower={r.count} checked={data["checked"]} primes={ps}')
        schedules+=1
    # Test the local power geometry on the actual proper prime-power support,
    # including nonunit residues. The weighted count theorem only uses units.
    powers=[]
    for p in primerange(2,65):
        k=2
        while p**k<=4096:
            powers.append((p**k,p,k));k+=1
    intervals=0
    for lo in (2,3,7,16,48,63,99,256,1000,2048,4095):
        for hi in (lo,min(4096,lo+1),min(4096,lo+99),4096):
            budget=power_budget(lo,hi)
            for q in range(1,33):
                fibres=[[] for _ in range(q)]
                for n,p,k in powers:
                    if lo<n<=hi:
                        assert iroot(lo,k)<p<=iroot(hi,k)
                        fibres[n%q].append((p,k))
                for fibre in fibres:
                    assert len(set(fibre))==len(fibre)
                    assert sum((F(1,k) for _,k in fibre),F(0))<=budget
                    intervals+=1
    for q,a,lo,hi in [(1,0,0,1),(8,1,0,9),(2,0,2**64-3,2**64-1),
                      (2**64-1,2**64-2,0,9),(1,0,2**64-1,2**64-1)]:
        status,_,data=run(binary,q,a,lo,hi,100,100)
        assert status=='EXHAUSTED' and data['complete'];controls+=1
    print(f'PASS EP3_handoffs={schedules} native_primes={3*schedules} native_decisions={decisions} root_brackets={roots} residue_power_fibres={intervals} controls={controls}')


if __name__=='__main__':
    main(sys.argv[1])

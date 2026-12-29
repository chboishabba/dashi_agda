"""Execute conditional EP scheduling -> original native verified acquisition.
Johl Brown / DASHI. The native executable trusts only its own prime receipts.
Run with the path to the compiled handoff executable as the first argument.
"""
import subprocess
import sys
from grh_ep_interval import search,verify
from sympy import isprime


def run(binary,q,a,lo,hi,target,budget):
    p=subprocess.run([binary,*map(str,(q,a,lo,hi,target,budget))],capture_output=True,text=True,timeout=10,check=True)
    lines=p.stdout.splitlines()
    primes=[int(line.split()[1]) for line in lines[:-1]]
    assert all(line.startswith('PRIME ') for line in lines[:-1])
    tag,status,*fields=lines[-1].split();assert tag=='RESULT'
    data={k:int(v) for k,v in (f.split('=') for f in fields)}
    assert len(primes)==data['primes'] and primes==sorted(set(primes))
    assert all(lo<p<=hi and p%q==a%q and isprime(p) for p in primes)
    assert data['checked']<=budget
    first=max(2,lo+1);first+=(a-first)%q
    candidates=list(range(first,min(hi+1,first+q*data['checked']),q))
    assert len(candidates)==data['checked'] and primes==[p for p in candidates if isprime(p)]
    assert data['complete']==int(first+q*data['checked']>hi)
    assert status==('FOUND' if len(primes)>=target else 'EXHAUSTED' if data['complete'] else 'INCOMPLETE')
    return status,primes,data


def main(binary):
    checks=0;decisions=0
    for q,a,lo,cap in [(3,1,3,10**7),(7,3,100,10**8),(49,2,1000,10**10),(121,7,500,10**12),(4097,1,4097,10**16)]:
        r=search(q,a,lo,cap,3,64,4);assert r and verify(r,q,a,lo,r.hi) and r.count>=3
        assert r.hi<2**64  # otherwise use the separate wide Pocklington lane
        status,primes,data=run(binary,q,a,lo,r.hi,3,10000)
        assert status=='FOUND' and len(primes)==3 and not data['complete']
        decisions+=data['checked'];checks+=1
        status,_,data=run(binary,q,a,lo,r.hi,3,0)
        assert status=='INCOMPLETE' and not data['checked'] and not data['primes'];checks+=1
    status,primes,data=run(binary,8,1,0,9,1,10)
    assert status=='EXHAUSTED' and not primes and data['complete'];checks+=1
    for args in [(0,1,0,100,1,10),(1,0,10,9,1,10),(1,0,0,100,0,10),(1,0,0,100,1,1000001),(1,0,0,2**64,1,1)]:
        p=subprocess.run([binary,*map(str,args)],capture_output=True,timeout=10)
        assert p.returncode==2 and not p.stdout;checks+=1
    print(f'PASS handoffs=5 native_primes=15 native_decisions={decisions} controls={checks-5}')


if __name__=='__main__':
    main(sys.argv[1])

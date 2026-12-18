from sympy import primerange
from math import isqrt

def acquire(q,a,lo,hi,budget):
    assert q>0 and 0<=lo<=hi and budget>=0
    start=max(2,lo+1); n=start+(a-start)%q
    found=[]; calls=0
    while n<=hi and calls<budget:
        calls+=1
        if all(n%d for d in range(2,isqrt(n)+1)): found.append(n)
        n+=q
    return found,n>hi,calls

def main():
    cases=0; calls=0; baseline=0
    for q in range(1,65):
        for a in range(q):
            for lo,hi in [(0,128),(19,97),(97,97),(99,101)]:
                ref=[p for p in primerange(lo+1,hi+1) if p%q==a]
                got,done,c=acquire(q,a,lo,hi,hi-lo)
                assert done and got==ref
                partial,done2,k=acquire(q,a,lo,hi,1)
                assert partial==ref[:len(partial)] and k<=1
                if done2: assert partial==ref
                else: assert c>1
                calls+=c; baseline+=max(0,hi-max(1,lo)); cases+=1
    assert acquire(8,1,0,9,99)==([],True,1)
    assert acquire(8,1,0,100,0)==([],False,0)
    print(f'PASS {cases} intervals, {calls} primality calls versus {baseline} baseline; budget and prime-power controls PASS')
if __name__=='__main__':main()

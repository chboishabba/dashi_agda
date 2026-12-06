"""Exact SU(N) Wilson quartic colour contraction in normalized trace metric.
Tests the representation-Casimir term; not a full one-loop coefficient.
"""
import sympy as S

def generators(n):
    for i in range(n):
        for j in range(i+1,n):
            a=S.zeros(n);a[i,j]=1;a[j,i]=-1;yield a
            a=S.zeros(n);a[i,j]=S.I;a[j,i]=S.I;yield a
    for k in range(1,n):
        yield S.diag(*([S.I]*k+[-k*S.I]+[0]*(n-k-1)))

def zero(M): return M.applyfunc(S.expand)==S.zeros(M.rows,M.cols)
def comm(a,b): return a*b-b*a

def main():
    count=0
    for n in (2,3,4,5):
        gs=list(generators(n)); weights=[-S.trace(a*a)/n for a in gs]
        assert len(gs)==n*n-1;count+=1
        for i,a in enumerate(gs):
            assert a.conjugate().T==-a and S.trace(a)==0 and weights[i]>0;count+=1
            for j,b in enumerate(gs):
                assert -S.trace(a*b)/n==(weights[i] if i==j else 0);count+=1
        CR=n*n-1;CA=2*n*n
        assert zero(sum((a*a/g for a,g in zip(gs,weights)),S.zeros(n))+CR*S.eye(n));count+=1
        for x in gs:
            assert zero(sum((comm(a,comm(a,x))/g for a,g in zip(gs,weights)),S.zeros(n))+CA*x);count+=1
            assert zero(sum((a*x*a/g for a,g in zip(gs,weights)),S.zeros(n))-(S.Rational(CA,2)-CR)*x);count+=1
            val=sum((4*S.trace(x*x*a*a)+2*S.trace(x*a*x*a))/g for a,g in zip(gs,weights))
            assert S.expand(val-(CA-6*CR)*S.trace(x*x))==0;count+=1
        print('SU',n,'normalized trace CR, CA, CA-6CR:',CR,CA,CA-6*CR,flush=True)
    print('EXACT',count,'PASS; partial Wilson colour contraction only')
if __name__=='__main__': main()

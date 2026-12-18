from fractions import Fraction as Q
from random import Random
from collections import Counter
from check_pnp_signed_moment_filter import solve_psd
class B:
    def __init__(self):self.count=Counter()
    def pay(self,k,n=1):self.count[k]+=n

def original(G,b):
    A=[[Q(z) for z in row] for row in G];c=list(map(Q,b));I=list(range(len(c)));history=[]
    while I:
        j=next((j for j,a in enumerate(A) if a[j]>0),None)
        if j is None:
            assert not any(c) and not any(z for row in A for z in row);break
        p=A[j][j];J=[i for i in range(len(I)) if i!=j]
        a=[A[j][i]/p for i in J];v=c[j]/p
        history.append((I[j],v,[(I[i],z) for i,z in zip(J,a)]))
        c=[c[i]-A[i][j]*v for i in J]
        A=[[A[i][k]-A[i][j]*z for k,z in zip(J,a)] for i in J]
        I=[I[i] for i in J]
    x=[Q(0)]*len(b)
    for j,v,row in reversed(history):x[j]=v-sum(z*x[i] for i,z in row)
    return x

def main():
    rng=Random(78);cases=singular=refused=0;old_backsolve=0
    for n in range(1,9):
        for rows in (1,n,n+3):
            for trial in range(30):
                # Actual weighted indicator Grams, plus rational control matrices.
                R=[[Q(rng.randrange(2)) if trial%3 else Q(rng.randrange(-3,4),rng.randrange(1,5)) for i in range(n)] for _ in range(rows)]
                if trial%3==1 and n>1:
                    for a in R:a[-1]=a[0]
                w=[Q(rng.randrange(0,4),1 if trial%3 else rng.randrange(1,5)) for _ in R]
                f=[Q(rng.randrange(-5,6),rng.randrange(1,6)) for _ in R]
                G=[[sum(wr*a[i]*a[j] for wr,a in zip(w,R)) for j in range(n)] for i in range(n)]
                b=[sum(wr*a[i]*fr for wr,a,fr in zip(w,R,f)) for i in range(n)]
                ref=original(G,b);g=sum(a*z for a,z in zip(b,ref))
                A=B();x=solve_psd(G,b,A,target=g)
                assert x==ref and sum(a*z for a,z in zip(b,x))==g
                Y=B();assert solve_psd(G,b,Y,target=g+Q(1,17)) is None
                assert Y.count['ternary_block_backsolve']==0 and Y.count['ternary_block_verify']==0
                old_backsolve+=A.count['ternary_block_backsolve'];refused+=1;cases+=1
                singular+=int(rows<n or (trial%3==1 and n>1))
        print('width',n,'PASS',flush=True)
    assert solve_psd([],[],B(),target=Q(1)) is None
    assert solve_psd([],[],B())==[]
    print('PASS',cases,'matched solutions,',singular,'guaranteed singular designs,',refused,'strict threshold refusals; avoided backsolve logical units',old_backsolve,flush=True)
if __name__=='__main__':main()

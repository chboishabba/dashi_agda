from fractions import Fraction as Q
from itertools import product

checks=0
def check(x):
    global checks
    assert x
    checks+=1

def g(m,r): return sum((r**l for l in range(m)),Q(0))/m
def S(k,r): return sum((r**l for l in range(k)),Q(0))
# Diagonal transfer entries, both orientations and unequal pads; no division at zero contrast.
for p,q in product([Q(1),Q(4,5),Q(1,3),Q(0)],repeat=2):
    for i,j,b,m,s,k in product([1,3,7],[1,4,8],[2,4],[1,2,3],[2,4],[1,2,3]):
        T=i+j+b; w=2+(m-1)*s+k*b
        if w>T: continue
        X=p**(i-1)*q**(j-1)*(q**b-p**b)
        BA=sum((p**(l*s)*q**((m-1-l)*s) for l in range(m)),Q(0))/m
        for u in range(T-w+1):
            v=T-w-u
            if u>i-1 or v>j-1: continue
            Y=p**u*q**v*BA*(q**(k*b)-p**(k*b))
            if p==q: check(X==Y==0); continue
            r=min(p,q)/max(p,q)
            loss=(j-1-v) if p>q else (i-1-u)
            check(abs(Y)*r**loss==abs(X)*g(m,r**s)*S(k,r**b))
            check(abs(Y)>=abs(X)*g(m,r**s)*S(k,r**b))
            for z in [Q(1,5),Q(1,2),Q(4,5)]:
                if r>=z: check(Y*Y>=X*X*g(m,z**s)**2*S(k,z**b)**2)
# Actual periodic translation-invariant finite histories with retained random label,
# conditionally independent private time noise, and a local generated conditional mark.
# q is a retained phase; x is a private full-period bit inventory.
for n in [4,8]:
    for bias in [Q(1,3),Q(1,2),Q(2,3)]:
        law=[]
        for phase in range(n):
            for x in product([0,1],repeat=n):
                pr=Q(1,n)
                for bit in x: pr*=bias if bit else 1-bias
                h=[Q((t+phase)%n)+x[t] for t in range(n)]
                gen=[Q((t+phase)%n)+bias for t in range(n)]
                law.append((pr,phase,h,gen))
        def var(vals):
            mean=sum(pr*a for (pr,*_),a in zip(law,vals))
            return sum(pr*(a-mean)**2 for (pr,*_),a in zip(law,vals))
        def avg(m,off,idx): return [sum(row[idx][(off+t)%n] for t in range(m))/m for row in law]
        def sub(a,b):return [x-y for x,y in zip(a,b)]
        for m in [1,2,4]:
            if 2*m>n: continue
            for idx in [2,3]:
                a=avg(m,0,idx); c=avg(m,m,idx); big=avg(2*m,0,idx)
                check(var(a)==var(c))
                check(var(a)-var(big)==var(sub(a,c))/4)
            check(var(avg(m,0,2))-var(avg(m,0,3))==bias*(1-bias)/m)
            check(var(sub(avg(m,0,2),avg(m,m,2)))-var(sub(avg(m,0,3),avg(m,m,3)))==2*bias*(1-bias)/m)
        for idx in [2,3]:
            m=1; total=Q(0)
            while 2*m<=n:
                total+=var(sub(avg(m,0,idx),avg(m,m,idx)));m*=2
            check(total==4*(var(avg(1,0,idx))-var(avg(m,0,idx))))
# Slow physical energy controls: b=2n, lambda=1-1/n^2; exact gap ratio tends to zero.
prev=Q(1)
for n in [4,8,16,32,64]:
    r=1-Q(1,n*n); b=2*n
    q=((1-r**b)/(1+r**b))**2
    check(0<q<prev);prev=q
print(f'{checks} exact rational assertions PASS')

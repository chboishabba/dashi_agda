"""Exact finite controls for radial Laplace correction and conditional contact law."""
from fractions import Fraction as Q
from math import factorial, comb
from random import Random
from itertools import product


def rising(a,n):
    r=Q(1)
    for j in range(n): r*=a+j
    return r


def cumulants(m):
    k=[Q(0)]*len(m)
    for n in range(1,len(m)):
        k[n]=m[n]-sum(comb(n-1,j-1)*k[j]*m[n-j] for j in range(1,n))
    return k


def run():
    count=0
    # First-order dual number normalization and cumulant transport.
    for d in range(1,33):
        a=Q(d,2)
        for b in (Q(-3,7), Q(0), Q(2,5)):
            N=16
            m=[rising(a,n) for n in range(N+1)]
            dm=[b*(rising(a,n+1)-a*m[n]) for n in range(N+1)]
            k=cumulants(m); dk=[Q(0)]*(N+1)
            for n in range(1,N+1):
                dk[n]=dm[n]-sum(comb(n-1,j-1)*(dk[j]*m[n-j]+k[j]*dm[n-j]) for j in range(1,n))
                assert k[n]==a*factorial(n-1)
                assert dk[n]==a*b*factorial(n)
                assert dm[n]==b*n*m[n]
                count+=3
    # Conditional product with a genuinely random exterior; independent
    # innovations only conditional on that exterior. Exact finite analogue.
    rng=Random(20261205)
    for trial in range(96):
        nw=4; exterior=[Q(1,3),Q(2,3)]
        weights=[[Q(rng.randrange(-4,5),7) for _ in range(nw)] for _ in range(2)]
        means=[]; covs=[]; fourth=[]; mixed=[]
        for e in range(2):
            probs=[Q(rng.randrange(1,5),5) for _ in range(nw)]
            mu=[Q(rng.randrange(-3,4)) for _ in range(nw)]
            m=[mu[i]+probs[i] for i in range(nw)]
            cm=[Q(0)]*5; cx=Q(0); v=Q(0)
            for xs in product((0,1),repeat=nw):
                pr=Q(1)
                for i,x in enumerate(xs): pr*=probs[i] if x else 1-probs[i]
                y=sum(weights[0][i]*(xs[i]-probs[i]) for i in range(nw))
                z=sum(weights[1][i]*(xs[i]-probs[i]) for i in range(nw))
                for k in range(5): cm[k]+=pr*y**k
                cx+=pr*y*z
                v+=pr*sum(weights[0][i]*(mu[i]+xs[i]) for i in range(nw))
            expected=sum(weights[0][i]*weights[1][i]*probs[i]*(1-probs[i]) for i in range(nw))
            var=sum(weights[0][i]**2*probs[i]*(1-probs[i]) for i in range(nw))
            k4=sum(weights[0][i]**4*probs[i]*(1-probs[i])*(1-6*probs[i]*(1-probs[i])) for i in range(nw))
            assert cm[1]==0
            assert cx==expected and cm[2]==var
            assert cm[4]==3*var**2+k4
            assert v==sum(weights[0][i]*m[i] for i in range(nw))
            count+=5
            means.append(v);covs.append(cx);fourth.append(cm[4]);mixed.append(cm[1]*(e+1))
        assert sum(p*x for p,x in zip(exterior,mixed))==0
        count+=1
    print(f'{count} exact rational assertions PASS')

if __name__=='__main__':
    run()

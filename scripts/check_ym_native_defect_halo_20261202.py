from itertools import product
from fractions import Fraction as Q
from math import prod


def flip(s, sites):
    return tuple(-v if i in sites else v for i,v in enumerate(s))


def anchored(f, s, pos):
    n=len(s); terms=[]; base=(1,)*n
    for i in range(n):
        previous=sorted(range(i), key=lambda j:(abs(pos[i]-pos[j]),j))
        t=list(base)
        def increment():
            u=t.copy(); u[i]=s[i]
            return f(tuple(u))-f(tuple(t))
        old=increment(); terms.append((i,0,old))
        for j in previous:
            t[j]=s[j]; new=increment()
            terms.append((i,abs(pos[i]-pos[j]),new-old)); old=new
    return terms


def tests():
    counts=[0,0,0]
    # Arbitrary even spin log-weights, including non-pairwise interactions.
    for seed in range(6):
        pos=[0,1,4,7]; n=len(pos); states=list(product((-1,1),repeat=n))
        def f(s):
            return sum((1+(seed+3*i+5*j)%5)*s[i]*s[j] for i in range(n) for j in range(i+1,n))+(seed-2)*prod(s)
        term={s:anchored(f,s,pos) for s in states}
        labels=[(i,r) for i,r,_ in term[states[0]]]
        scopes=[{j for j in range(n) if abs(pos[i]-pos[j])<=r} for i,r in labels]
        even={s:tuple(Q(a[2]+b[2],2) for a,b in zip(term[s],term[flip(s,range(n))])) for s in states}
        for s in states:
            assert sum(t[2] for t in term[s])+f((1,)*n)==f(s); counts[0]+=1
            assert sum(even[s])+f((1,)*n)==f(s); counts[0]+=1
            assert even[s]==even[flip(s,range(n))]; counts[0]+=1
            for k,scope in enumerate(scopes):
                assert even[s][k]==even[flip(s,set(range(n))-scope)][k]; counts[0]+=1
        # Min activation for each nonconstant even potential; use positive rational factors 2^Phi.
        keep=[k for k in range(len(labels)) if len({even[s][k] for s in states})>1]
        factors={s:[Q(2)**int(even[s][k]) for k in keep] for s in states}
        assert all(v.denominator==1 for s in states for v in even[s]); counts[0]+=1
        mins=[min(factors[s][j] for s in states) for j in range(len(keep))]
        totals=[Q(0)]*(1<<len(keep)); norm=[Q(0)]*len(totals)
        for s in states:
            for mask in range(len(totals)):
                w=prod(factors[s][j]-mins[j] if mask>>j&1 else mins[j] for j in range(len(keep)))
                totals[mask]+=w*s[0]*s[-1]; norm[mask]+=w
        z=sum(prod(factors[s]) for s in states)
        assert sum(norm)==z; counts[1]+=1
        assert sum(totals)==sum(prod(factors[s])*s[0]*s[-1] for s in states); counts[1]+=1
        for mask,t in enumerate(totals):
            seen={0}
            while True:
                new=seen.union(*(scopes[k] for j,k in enumerate(keep) if mask>>j&1 and seen.intersection(scopes[k])))
                if new==seen: break
                seen=new
            if n-1 not in seen:
                assert t==0; counts[1]+=1
    # Enumerate all distinct chains of up to three balls on a finite line.
    # Check distance bound and product counting envelope, including coincident endpoints.
    sites=range(7)
    for r,s in product(range(3),repeat=2):
        for n in range(1,4):
            for radii in product(range(3),repeat=n):
                chains=0
                for xs in product(sites,repeat=n):
                    if len(set(xs))!=n or abs(xs[0])>r+radii[0]: continue
                    if any(abs(xs[i]-xs[i+1])>radii[i]+radii[i+1] for i in range(n-1)): continue
                    chains+=1
                    if abs(xs[-1]-6)<=radii[-1]+s:
                        assert 6<=r+s+2*sum(radii); counts[2]+=1
                cap=(2*(r+radii[0])+1)*prod(2*(radii[i]+radii[i+1])+1 for i in range(n-1))
                assert chains<=cap; counts[2]+=1
    print('anchored exact localization:',counts[0],'PASS')
    print('even activation normalization/cancellation:',counts[1],'PASS')
    print('distinct-ball chain geometry:',counts[2],'PASS')
    print('TOTAL:',sum(counts),'PASS')

if __name__=='__main__': tests()

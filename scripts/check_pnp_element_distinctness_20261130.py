"""Exact finite-control ED, actual tape ownership and adaptive rectangle checks."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb, factorial
import json

# Work tape alphabet: L, #, A, B, 0,1,a,b,$,blank. No length-dependent state.
# Input: #word#word...$; every word nonempty binary. Delimiters count in N.
def step(q,v,x):
    if q=='copy': return ('copy',x,1,True) if x!='$' else ('home','$',-1,True)
    if q=='home': return ('first',v,1,False) if v=='L' else (q,v,-1,False)
    if q=='first': return ('findB','A',1,False) if v=='#' else ('yes',v,0,False)
    if q=='findB':
        if v=='#': return ('backA','B',-1,False)
        if v=='$': return ('yes',v,0,False)
        return q,v,1,False
    if q=='backA': return ('scanA',v,1,False) if v=='A' else (q,v,-1,False)
    if q=='scanA':
        if v in '01': return ('toB'+v,'a' if v=='0' else 'b',1,False)
        if v in 'ab': return q,v,1,False
        return ('endB',v,1,False) if v!='B' else ('checkEnd',v,1,False)
    if q in ('toB0','toB1','endB'):
        return (('checkEnd' if q=='endB' else 'scanB'+q[-1]),v,1,False) if v=='B' else (q,v,1,False)
    if q in ('scanB0','scanB1','checkEnd'):
        if v in 'ab': return q,v,1,False
        if q=='checkEnd': return ('cleanHome',v,-1,False) if v in '01' else ('no',v,0,False)
        if v==q[-1]: return ('backA','a' if v=='0' else 'b',-1,False)
        return 'cleanHome',v,-1,False
    if q=='cleanHome': return ('clean',v,1,False) if v=='L' else (q,v,-1,False)
    if q=='clean':
        if v=='$': return 'seekB',v,-1,False
        return q,{'a':'0','b':'1'}.get(v,v),1,False
    if q=='seekB': return ('nextB','#',1,False) if v=='B' else (q,v,-1,False)
    if q=='nextB':
        if v=='#': return 'backA','B',-1,False
        if v=='$': return 'advanceA',v,-1,False
        return q,v,1,False
    if q=='advanceA': return ('nextA','#',1,False) if v=='A' else (q,v,-1,False)
    if q=='nextA':
        if v=='#': return 'findB','A',1,False
        if v=='$': return 'yes',v,0,False
        return q,v,1,False
    raise AssertionError(q)

def run(inp):
    tape={0:'L'}; q='copy'; h=1; p=0; trace=[]
    while q not in ('yes','no'):
        v=tape.get(h,'_'); x=inp[p] if q=='copy' else '_'
        r,w,d,read=step(q,v,x); tape[h]=w
        trace.append((q,h,p,r,h+d,p+read,w))
        q,h,p=r,h+d,p+read
        assert len(trace)<1000000 and h>=0
    return q=='yes',trace

def encode(words,w): return ''.join('#'+format(x,f'0{w}b') for x in words)+'$'

def label(trace,b):
    c=Counter(min(h,j) for _,h,_,_,j,_,_ in trace if h!=j)
    hi=max(max(h,j) for _,h,_,_,j,_,_ in trace)
    cuts=tuple(min(range(i,i+b),key=lambda k:(c[k],k)) for i in range(0,hi,b) if i+b<=hi)
    # Full global candidate range may be fixed at T; unvisited edges have count 0.
    # For finite calibration this visited-range rule is diagnostic, not the proof's label.
    owner=lambda h:sum(k<h for k in cuts)
    owned=tuple(owner(h) for q,h,p,r,j,z,w in trace if z>p)
    crossings=tuple((t,r,j,z) for t,(q,h,p,r,j,z,w) in enumerate(trace,1) if owner(h)!=owner(j))
    assert len(crossings)*b<=sum(c.values())<=len(trace)
    return cuts,crossings,owned

def campaign():
    stats=Counter(); rows=[]
    for m in (2,3,4,5):
        w=(m-1).bit_length(); labels=defaultdict(list); times=[]
        for words in product(range(m),repeat=m):
            yes,tr=run(encode(words,w)); assert yes==(len(set(words))==m)
            stats['runs']+=1;stats['steps']+=len(tr)
            if yes:
                times.append(len(tr)); stats['yes']+=1
                for b in (2,4,8):
                    cuts,cross,owned=label(tr,b); stats['ownership_checks']+=1
                    assert len(owned)==m*(w+1)+1
                    labels[b,cuts,cross,owned].append(words)
        # Exact permutation rectangle capacity with exceptional symbols fixed.
        for k in range(1,m):
            assert factorial(k)*factorial(m-k)*comb(m,k)==factorial(m)
            stats['capacity_checks']+=1
        rows.append(dict(m=m,width=w,N=m*(w+1)+1,yes=factorial(m),max_steps=max(times),labels=len(labels)))
    # Every balanced partition of positions into two groups, all permutations,
    # conditional group-value sets have precisely k!(m-k)! completions.
    for m in range(2,8):
        from itertools import combinations
        for k in range(1,m):
            for I in combinations(range(m),k):
                C=Counter(tuple(sorted(p[i] for i in I)) for p in permutations(range(m)))
                assert len(C)==comb(m,k) and set(C.values())=={factorial(k)*factorial(m-k)}
                stats['permutation_fibres']+=len(C)
    return dict(status='PASS',stats=dict(stats),rows=rows)

if __name__=='__main__': print(json.dumps(campaign(),indent=2))

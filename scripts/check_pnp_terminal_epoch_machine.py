#!/usr/bin/env python3
"""Literal finite-control, one-way-input/two-way-work-head promise separator.
Not an MCSP decider. No length/period header. Original AND/OR/NOT low/high
status of the Section29 family follows from that section, not this machine.
"""
from random import Random
from itertools import product
from collections import deque

# Work symbol 2 is blank, as in the original Machine. Input 2 is EOF.
ALPHABET=(0,1,'_', 'C','D','E','M','N',(0,0),(0,1),(1,0),(1,1))
ACCEPT=-1; REJECT=-2

def local(state,w,a):
    """One total finite transition. State parameters are only Boolean flags."""
    phase,*p=state
    def go(s,*args,write=w,move=0,take=False):return (s,*args),write,move,take
    def halt(b):return ACCEPT if b else REJECT,w,0,False
    def valid():return isinstance(w,tuple)
    if phase in ('skip0','skip1','skip2'):
        if a==2:return halt(False)
        return go({'skip0':'skip1','skip1':'skip2','skip2':'initC'}[phase],take=True)
    if phase=='initC':return go('initP',write='C',move=1)
    if phase=='initP':return go('initE',write=0,move=1)
    if phase=='initE':return go('initLeft',write='E',move=-1)
    if phase=='initLeft':return go('initB1',move=-1) if w=='C' else go('initLeft',move=-1)
    if phase=='initB1':return go('initB2',write=(1,0),move=-1)
    if phase=='initB2':return go('initD',write=(1,0),move=-1)
    if phase=='initD':return go('resetReturn',False,False,write='D',move=1)
    if phase=='resetReturn':
        last,odd=p
        return go('reset',last,odd,move=-1) if w=='C' else go('resetReturn',last,odd,move=1)
    if phase=='reset':
        last,odd=p
        if w=='D':return go('startFirst',last,odd,move=1)
        if valid():return go('reset',last,odd,write=(w[0],w[0]),move=-1)
    if phase=='startFirst':
        last,odd=p
        return go('block',last,odd,True,True,move=1) if w=='C' else go('startFirst',last,odd,move=1)
    if phase=='block':
        last,odd,first,ok=p
        if w=='E':return go('blockReturn',last,odd,ok,move=-1)
        if w in (0,1):
            if a==2:return halt(last)
            return go('block',last,odd,first,ok and (first or w==a),write=a if first else w,move=1,take=True)
    if phase=='blockReturn':
        last,odd,ok=p
        return go('dec',last,odd,ok,True,False,move=-1) if w=='C' else go('blockReturn',last,odd,ok,move=-1)
    if phase=='dec':
        last,odd,ok,borrow,nonzero=p
        if w=='D':
            if borrow:return halt(False)
            return go('decReturn',last,odd,ok,nonzero,move=1)
        if valid():
            b,c=w;v=c^int(borrow)
            return go('dec',last,odd,ok,borrow and not c,nonzero or bool(v),write=(b,v),move=-1)
    if phase=='decReturn':
        last,odd,ok,nonzero=p
        if w!='C':return go('decReturn',last,odd,ok,nonzero,move=1)
        if nonzero:return go('block',last,odd,False,ok,move=1)
        if a==2:return halt(ok)
        if not odd:return go('doubleB',ok,False,move=-1)
        return go('findOld',ok,move=1)
    if phase=='doubleB':
        last,carry=p
        if w=='D':
            if not carry:return halt(False)
            return go('newD',last,write=(1,0),move=-1)
        if valid():return go('doubleB',last,bool(w[0]),write=(int(carry),0),move=-1)
    if phase=='newD':return go('resetReturn',p[0],True,write='D',move=1)
    if phase=='findOld':
        last=p[0]
        if w=='M':return go('findOld',last,move=1)
        if w in (0,1):return go('seekE',last,write='M',move=1)
        if w in ('N','E'):return go('clearReturn',last,move=-1)
    if phase=='seekE':return go('newE',p[0],write='N',move=1) if w=='E' else go('seekE',p[0],move=1)
    if phase=='newE':return go('growReturn',p[0],write='E',move=-1)
    if phase=='growReturn':return go('findOld',p[0],move=1) if w=='C' else go('growReturn',p[0],move=-1)
    if phase=='clearReturn':return go('clear',p[0],move=1) if w=='C' else go('clearReturn',p[0],move=-1)
    if phase=='clear':return go('clearEnd',p[0],move=-1) if w=='E' else go('clear',p[0],write=0,move=1)
    if phase=='clearEnd':return go('reset',p[0],False,move=-1) if w=='C' else go('clearEnd',p[0],move=-1)
    return halt(False)

def compile_machine():
    states=[('skip0',)];ids={states[0]:0};M={};i=0
    while i<len(states):
        state=states[i]
        for w,a in product(range(len(ALPHABET)),range(3)):
            q,v,d,take=local(state,ALPHABET[w],a)
            if isinstance(q,tuple):
                if q not in ids:ids[q]=len(states);states.append(q)
                q=ids[q]
            M[i,w,a]=(q,ALPHABET.index(v),d,take)
        i+=1
    assert len(M)==len(states)*len(ALPHABET)*3
    return M,len(states)

M,Q=compile_machine()
def run(word):
    q=h=p=t=0;N=len(word);tape={}
    while q>=0:
        q,w,d,take=M[q,tape.get(h,2),word[p] if p<N else 2]
        tape[h]=w;h+=d;p+=int(take and p<N);t+=1
        assert t<=100*(N+1),'unexpected loop'
    return q==ACCEPT,t

def main():
    rng=Random(3002);checks=0;worst=0
    print('states',Q,'symbols',len(ALPHABET),'transitions',len(M),flush=True)
    for n in range(5,12):
        N=1<<n;k=(n-3)//2;a=1<<k
        for _ in range(12):
            u=tuple(rng.randrange(2) for j in range(a));v=list(u);v[rng.randrange(a)]^=1;v=tuple(v)
            x=u*(N//a);y=v*(N//a);z=u*(N//(2*a))+v*(N//(2*a))
            for w,expected in ((x,True),(y,True),(z,False),(y[:N//2]+x[N//2:],False)):
                r,t=run(w);assert r==expected;checks+=1;worst=max(worst,t/N)
    print('promise controls',checks,'peak transitions/N',worst,flush=True)
    for n in (12,14,16):
        N=1<<n;a=1<<((n-3)//2);u=tuple(rng.randrange(2) for j in range(a));v=list(u);v[-1]^=1;v=tuple(v)
        lo,t=run(u*(N//a));hi,q=run(u*(N//(2*a))+v*(N//(2*a)))
        assert lo and not hi;print('large',N,a,t,q,flush=True)
    # Total runtime on every small arbitrary word (not a correctness claim).
    count=0
    for n in range(0,13):
        for w in product(range(2),repeat=n):run(w);count+=1
    print('arbitrary small inputs',count,flush=True)
if __name__=='__main__':main()

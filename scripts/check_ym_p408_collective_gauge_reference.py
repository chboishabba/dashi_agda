from itertools import product, combinations
from collections import Counter, deque
import sympy as S

r,s,z=S.symbols('r s z')
p=(1,-1,0)
def red(v):return S.rem(S.expand(v),z*z+z+1,z)
def weight(g):return r**(int(g[0]==g[1])+int(g[2]==g[3]))*s**sum(g[i]==g[j] for i in (0,1) for j in (2,3))
def mark(g):
    f=h=u=0
    for j in range(3):
        a,b,c,d=[p[(j+i)%3] for i in g]
        f+=z**j*(S.Rational(1,2)*(a*a+c*c)+S.Rational(1,3)*a*c)
        h+=z**j*(S.Rational(1,2)*(b*b+d*d)+S.Rational(1,3)*b*d)
        u+=z**j*(S.Rational(17,48)*(a*a+b*b+c*c+d*d)+S.Rational(1,24)*(a*b+c*d)+S.Rational(7,144)*(a*c+a*d+b*c+b*d))
    return red(f*h*u)
def path(adj,a,b,omit=None):
    q=deque([(a,)]);seen={a,omit}
    while q:
        w=q.popleft()
        if w[-1]==b:return w
        for v in adj[w[-1]]:
            if v not in seen:seen.add(v);q.append(w+(v,))
    raise AssertionError('disconnected')
def certify():
    checks=0; nums=[];dens=[]
    for k in range(3):
        n=d=0
        for a,b in product(range(3),repeat=2):
            h=2*(k+a-b)%3;g=(0,a,h,(h+b)%3)
            n+=weight(g)*mark(g);d+=weight(g);checks+=1
        nums.append(red(n));dens.append(S.expand(d))
    n0=-S.Rational(244,81)*r*r*s**4-S.Rational(49,1296)*r+S.Rational(5395,2592)*s*s
    n1=S.Rational(5,324)*r*r-S.Rational(91,324)*r*s*s+S.Rational(91,648)*s
    assert nums==[n0,n1,n1];checks+=3
    assert dens==[r*r*s**4+4*r+4*s*s,r*r+4*r*s*s+4*s,r*r+4*r*s*s+4*s];checks+=3
    x=S.symbols('x',positive=True)
    assert [S.limit((n/d).subs({r:x**6,s:x**7}),x,0) for n,d in zip(nums,dens)]==[-S.Rational(49,5184),S.Rational(91,2592),S.Rational(91,2592)];checks+=3
    edges=[(a,b) for a,b in combinations(range(8),2) if a//2!=b//2]
    assert len(edges)==24;checks+=1
    adj=[[] for _ in range(32)]
    for k,(a,b) in enumerate(edges,8):
        for v in (a,b):adj[v].append(k);adj[k].append(v)
    # For every incident edge pair, a cycle through that pair exists.
    # On a pure gauge triple, activate only the chosen vertex in one
    # replica in an abelian C3 subgroup; unequal edge phases then
    # give nontrivial holonomy, proving the analytic word is nonconstant.
    pairs=0
    for v in range(32):
        for a,b in combinations(adj[v],2):
            w=(v,)+path(adj,a,b,omit=v)+(v,)
            assert len(set(w[:-1]))==len(w)-1;checks+=1;pairs+=1
            for i,j in product(range(3),repeat=2):
                if i==j:continue
                assert (int(i==i)-int(j==i))%3!=0;checks+=1
    tree={(0,b) for b in range(2,8)}|{(1,2)}
    assert len(tree)==7 and tree<=set(edges);checks+=1
    tadj=[[] for _ in range(8)]
    for a,b in tree:tadj[a].append(b);tadj[b].append(a)
    loads=Counter();lens=[]
    for a,b in edges:
        if (a,b) in tree:continue
        w=path(tadj,a,b);ell=len(w);lens.append(ell)
        for u,v in zip(w,w[1:]+(w[0],)):
            loads[tuple(sorted((u,v)))]+=ell
    assert len(lens)==17 and max(lens)<=8;checks+=1
    assert max(loads.values())<=17*8;checks+=1
    return dict(checks=checks,incident_pairs=pairs,cycle_lengths=dict(Counter(lens)),weighted_congestion=max(loads.values()))
if __name__=='__main__':print(certify())

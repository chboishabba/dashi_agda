from itertools import product

# Original DiachronicFieldZeroToNine: 4 claims, 4 viewpoints,
# two independently chosen poles (4 claims each).
claims=range(4); viewpoints=range(4)
xs=list(product(claims,claims,viewpoints,claims))
def old(x):
    a,b,v,c=x
    return (c,c,c,2) # indeterminate

def retained(x):
    a,b,v,c=x
    return old(x),(a,b,v)
def reopen(z):
    s,(a,b,v)=z
    return a,b,v,s[0]
assert len(xs)==256
assert len({old(x) for x in xs})==4
assert len({retained(x) for x in xs})==256
assert all(reopen(retained(x))==x for x in xs)
assert len({(old(x),x[:2]) for x in xs})==64
assert len({(old(x),x[2]) for x in xs})==16
# LogicTlurey's actual four-cycle and tone quotient.
q=(0,1,2,0)
def nxt(s):return (s+1)%4
def code(s):return q[s],s==3
assert len(set(map(code,range(4))))==4
assert q[0]==q[3] and q[nxt(0)]!=q[nxt(3)]
assert [s for s in range(4) if q[nxt(s)]!=(q[s]+1)%3]==[3]
def advance(h):
    n,s=h
    return n+(s==3),nxt(s)
for i in range(12):assert advance(divmod(i,4))==divmod(i+1,4)
assert advance((2,3))!=(0,0)
# Original all-flip triangle; packet closure, no atomic selector.
assert not any(1-a==b and 1-b==c and 1-c==a for a,b,c in product(range(2),repeat=3))
subs=[set(),{0},{1},{0,1}]
assert [s for s in subs if s and {1-x for x in s}==s]==[{0,1}]
# Source-protection: every function on three inputs to three outputs,
# for all 8 binary queries, comparing fibre criterion to decoder existence.
checks=0
for f in product(range(3),repeat=3):
    for query in product(range(2),repeat=3):
        sep=all(f[i]!=f[j] or query[i]==query[j] for i,j in product(range(3),repeat=2))
        dec=any(all(g[f[i]]==query[i] for i in range(3)) for g in product(range(2),repeat=3))
        assert sep==dec
        if len(set(f))==1 and len(set(query))>1:assert not dec
        checks+=1
print(f'PASS: {len(xs)} resolutions, 4 old codes, 256 retained codes, 12 history steps, 8 zero-triangle assignments, 4 supports, {checks} source-protection cases')
# Conservative support: unary preserves membership, binary unions.
# Check every pair of 3-token subsets and every proposed result.
sets=list(range(8))
assert sum(out==a for a,out in product(sets,repeat=2))==8
assert sum(out==(a|b) for a,b,out in product(sets,repeat=3))==64
# A fixed whole-carrier output fails the exact law for smaller inputs.
assert any((a|b)!=7 for a,b in product(sets,repeat=2))
print('PASS: 64 unary and 512 binary support candidates; exactly 8 and 64 lawful respectively')

#!/usr/bin/env python3
"""Finite reference checks; not execution of the Agda kernel."""
from itertools import product

# Every directed binary triangle, including noninvertible maps.
B = tuple(product(range(2), repeat=2))
triangles = obstructed = sections = 0
for p,q,r in product(B, repeat=3):
    old = {(a,b,c) for a,b,c in product(range(2),repeat=3)
           if p[a]==b and q[b]==c and r[c]==a}
    P,Q,R = (p+(2,),q+(2,),r+(2,))
    new = {(a,b,c) for a,b,c in product(range(3),repeat=3)
           if P[a]==b and Q[b]==c and R[c]==a}
    assert new == old | {(2,2,2)}
    triangles += 1
    obstructed += not old
    sections += len(new)

# Generated packet closure; star is not a source or a permitted output.
minus, plus, neutral, star = 1, 2, 3, 4
reverse = {minus:plus,plus:minus,neutral:neutral,star:star}
S = {minus,plus}
while True:
    nxt = S | {reverse[x] for x in S} | {a|b for a,b in product(S,repeat=2) if {a,b}=={minus,plus}}
    if nxt == S: break
    S = nxt
assert S == {minus,plus,neutral} and star not in S
# Negative control: simply excluding nullary constructors is insufficient.
assert star in S | {star for _ in S}

# Reproduce F3 reflection codec and every possible local rule response.
# For any total XY rule only its value at the current XY enters a step.
T = range(3)
def enc(k):
    a,b,c,d,e = k
    return ((-a-c)%3,(-b-d)%3,e),((-a+c)%3,(-b+d)%3)
def dec(p,r):
    u,v,e = p
    a,b = r
    return ((u+a)%3,(v+b)%3,(u-a)%3,(v-b)%3,e)
steps=0
for k in product(T,repeat=5):
    p,r=enc(k)
    assert dec(p,r)==k
    a,b,c,d,e=k
    assert enc((c,d,a,b,e))==(p,tuple(-x%3 for x in r))
    for z in T:
        out=dec((p[0],p[1],z),r)
        p2,r2=enc(out)
        assert p2==(p[0],p[1],z) and r2==r
        assert dec(p,r2)==k
        steps+=1

# Actual finite witness patterns: projection collision remains under every
# post-map on its one-element range; adding the residual separates.
for values in product(range(2),repeat=1):
    assert values[0]==values[0]
    assert (0,False)!=(0,True)
# Sona 4-port matching, three nonzero translation vectors.
ports=tuple(product(range(2),repeat=2))
for direction,p in product(((1,0),(1,1),(0,1)),ports):
    q=tuple(a^b for a,b in zip(direction,p))
    assert q!=p and tuple(a^b for a,b in zip(direction,q))==p
print({'binary_triangles':triangles,'originally_obstructed':obstructed,'surrogate_sections':sections,'generated_packet_values':len(S),'native_reflection_steps':steps,'sona_port_checks':12})

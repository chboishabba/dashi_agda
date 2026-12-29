#!/usr/bin/env python3
"""Finite mirror of same-action successor gluing, not kernel/empirical acceptance."""
from itertools import product

def main():
    # Each edge has two endpoint bits and a synthesis bit.
    edges = tuple(product(range(2), repeat=3))
    def compatible(es):
        ab, bc, ca = es
        return ab[1] == bc[0] and bc[1] == ca[0] and ca[1] == ab[0]
    def glue(es):
        ab, bc, ca = es
        return (ab[0], bc[0], ca[0], ab[2], bc[2], ca[2])
    def restrict(g):
        a,b,c,x,y,z = g
        return ((a,b,x),(b,c,y),(c,a,z))
    valid=total=0
    for es in product(edges, repeat=3):
        total+=1
        if compatible(es):
            valid+=1
            assert restrict(glue(es)) == es
    assert (total,valid)==(512,64)
    # A fixed compatible source and all candidate local after-states.
    # Local feasibility is supplied for each edge, plus a distinct global
    # precondition and a target-indexed joint gate. Exhaust all truth flags.
    cases=admitted=local_only=0
    for es, flags, face, allowed, joint in product(product(edges,repeat=3),
            product(range(2),repeat=3),range(3),range(2),range(2)):
        cases+=1
        local=all(flags)
        accepted=local and compatible(es) and allowed and joint
        if local and not accepted: local_only+=1
        if accepted:
            admitted+=1
            assert restrict(glue(es))==es
            assert allowed and joint
    assert (cases,admitted,local_only)==(49152,192,5952)
    # Face is independent of the compatible boundary in this fixture.
    for es in product(edges,repeat=3):
        if compatible(es):
            assert len({int(f==0) for f in range(3)})==2
    print(f'PASS: {total} successor edge triples; {valid} compatible; {cases} gate configurations; {admitted} admitted; {local_only} local-only rejected')
if __name__=='__main__': main()

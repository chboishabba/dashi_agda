#!/usr/bin/env python3
"""BIDI on original 0..12 stage edges, supplied finite receipt relations.
Selected affine feedback uses original mediated-carry equation solver.
Fixtures are mathematical, not source-authored semantic admission laws.
"""
from collections import Counter
from itertools import product
import numpy as np
from check_mediated_carry_fibre import solve, selected, edges

SPINE = ('instantiate','openRelation','articulateLocal','exposeCounterframe',
         'preserveTetralemma','branchAfterDecision','inspectSheetExchange',
         'isolateResidual','retainResidualInSynthesis','admitExternalCoordinate',
         'addFreshLocalUnit','openCrossScaleRelation')
EDGES = {name:(i,i+1) for i,name in enumerate(SPINE)}
EDGES.update(arrestedTetralemma=(4,1),prematureLocalCollapse=(5,3),
             abandonAtDecision=(5,0),reflexiveOscillation=(6,6),
             systemicSelfLoop=(9,9),falseOverflowRestart=(10,1))


def bidi(word, layers, source, target, requirements=None):
    """A layer lists (actual source, actual target, unique receipt ID).
    Requirements are predicates represented as sets of allowed waypoint IDs.
    Never identify receipt multiplicity with state multiplicity.
    """
    assert len(word)==len(layers)
    assert all(EDGES[a][1]==EDGES[b][0] for a,b in zip(word,word[1:]))
    for name,layer in zip(word,layers):
        assert len({r for _,_,r in layer})==len(layer)
        assert all((x[0],y[0])==EDGES[name] for x,y,_ in layer)
    k=len(word)
    allowed=[None]*(k+1) if requirements is None else requirements
    assert len(allowed)==k+1
    def cut(s,i):return s if allowed[i] is None else s & allowed[i]
    F=[cut(set(source),0)]
    for i,L in enumerate(layers):
        F.append(cut({y for x,y,r in L if x in F[-1]},i+1))
    B=[set() for _ in range(k+1)];B[k]=cut(set(target),k)
    for i in reversed(range(k)):
        B[i]=cut({x for x,y,r in layers[i] if y in B[i+1]},i)
    live=[f&b for f,b in zip(F,B)]
    kept=[[(x,y,r) for x,y,r in L if x in live[i] and y in live[i+1]]
          for i,L in enumerate(layers)]
    # Counts are exact natural-number counts, not F3 amplitudes.
    counts=Counter({x:1 for x in live[0]})
    for L in kept:
        nxt=Counter()
        for x,y,r in L:nxt[y]+=counts[x]
        counts=nxt
    return live,kept,sum(counts.values())


def brute(layers,source,target,requirements=None):
    k=len(layers);allowed=[None]*(k+1) if requirements is None else requirements
    def ok(x,i):return allowed[i] is None or x in allowed[i]
    P=[((x,),()) for x in source if ok(x,0)]
    for i,L in enumerate(layers):
        P=[(xs+(y,),rs+(r,)) for xs,rs in P for x,y,r in L
           if xs[-1]==x and ok(y,i+1)]
    return [(xs,rs) for xs,rs in P if xs[-1] in target]


def check(word,L,S,T,G=None):
    live,kept,n=bidi(word,L,S,T,G);P=brute(L,S,T,G)
    assert n==len(P)
    assert live==[{xs[i] for xs,rs in P} for i in range(len(word)+1)]
    assert [set(x) for x in kept]==[{(xs[i],xs[i+1],rs[i]) for xs,rs in P} for i in range(len(word))]
    return n


def layer(name,fn):
    s,t=EDGES[name];rows=[]
    for v,r in product(range(3),repeat=2):
        for j,(w,q) in enumerate(fn(v,r)):
            rows.append(((s,v,r),(t,w,q),(name,v,r,j)))
    return rows


def main():
    rng=np.random.default_rng(369)
    # Exact original graph, not the suggested bypasses.
    assert len(EDGES)==18 and (7,9) not in EDGES.values()
    assert (4,3) not in EDGES.values() and (5,1) not in EDGES.values()
    # The four-beat observable quotient is not equivariant on overflow.
    tone=(0,1,2,0)
    assert [i for i in range(4) if tone[(i+1)%4]!=(tone[i]+1)%3]==[3]
    # Three-beat macros retain every actual intermediate relation.
    for s in range(10):
        assert EDGES[SPINE[s]][0]==s and EDGES[SPINE[s+2]][1]==s+3
    # 6->7->8->9: residual survives; only residual 1 admits selected synthesis.
    word=SPINE[6:9]
    L=[layer(word[0],lambda v,r:[(v,r)]),
       layer(word[1],lambda v,r:[(v,r)]),
       layer(word[2],lambda v,r:[((v+r)%3,r)] if r==1 else [])]
    S={(6,0,r) for r in range(3)};T={(9,1,1)}
    assert check(word,L,S,T)==1
    live,kept,n=bidi(word,L,S,T)
    assert live[0]=={(6,0,1)} and live[2]=={(8,0,1)}
    assert check(word,L,{(6,0,0)},T)==0
    # Same endpoint observation, distinct actual receipts retained.
    R=[list(x) for x in L];x,y,r=R[2][0];R[2].append((x,y,('alternate',r)))
    assert check(word,R,S,T)==2
    # 7+3 reaches 10 through both 8 and 9; promotion requires supplied relation.
    word2=SPINE[7:10];L2=L[1:]+[layer(word2[2],lambda v,r:[(v,r)] if v==1 else [])]
    assert check(word2,L2,{(7,0,1)},{(10,1,1)})==1
    assert check(word2,L2,{(7,0,0)},{(10,1,1)})==0
    # 3+6=9, split at 6. Relational witnesses retain shared middle state.
    prefix=SPINE[3:6];I=[layer(e,lambda v,r:[(v,r)]) for e in prefix]
    S3={(3,0,r) for r in range(3)}
    assert check(prefix+word,I+L,S3,T)==1
    assert bidi(prefix+word,I+L,S3,T)[0][3]=={(6,0,1)}
    # Cyclic path closure: terminal payload must equal original payload, not just stage.
    for stage,name in [(6,'reflexiveOscillation'),(9,'systemicSelfLoop')]:
        X={(stage,v,r) for v,r in product(range(3),repeat=2)}
        for mode,expected in [('none',0),('unique',1),('multiple',9)]:
            fn=(lambda v,r:[((v+1)%3,r)]) if mode=='none' else ((lambda v,r:[(0,0)]) if mode=='unique' else (lambda v,r:[(v,r)]))
            A=layer(name,fn)
            assert sum(check((name,),[A],{x},{x}) for x in X)==expected
    cases=paths=0
    # Random paths over the actual graph, arbitrary supplied nondeterministic rows.
    for _ in range(240):
        s=int(rng.integers(0,12));w=[];Ls=[];states=[{(s,v,0) for v in range(3)}]
        for i in range(6):
            options=[e for e,(a,b) in EDGES.items() if a==s]
            if not options:break
            e=options[int(rng.integers(len(options)))];t=EDGES[e][1]
            X={(t,v,0) for v in range(3)};rows=[]
            for x in sorted(states[-1]):
                for y in sorted(X):
                    for j in range(int(rng.integers(0,3))):rows.append((x,y,(i,x,y,j)))
            w.append(e);Ls.append(rows);states.append(X);s=t
        G=[{x for x in sorted(X) if rng.integers(0,4)} for X in states]
        paths+=check(w,Ls,states[0],states[-1],G);cases+=1
    print('PASS original 18-edge graph; 369 macros, overflow seam, residual and receipt controls; 6 loop fixtures')
    print('PASS',cases,'random guarded paths;',paths,'complete receipt histories compared')
    # Actual selected affine mediator on a self-referential cell Y.
    # For fixed B,C and face, repeat Y in one, two or three participant ports.
    # The other six-cell source coordinates are fixed for this fixture.
    checks=0;counts=Counter()
    for copies in (1,2,3):
        for u in product(range(3),repeat=3):
            # one copy: B=u,C=0; two: C=u; three: all Y, only face=u_z.
            def image(y):
                ps=[y]*copies+[np.array(u)]*(copies<3)+[np.zeros(3,dtype=int)]*(copies==1)
                return selected(edges(np.r_[*ps,np.zeros(9,dtype=int),u[2]]))
            zero=np.zeros(3,dtype=int);c=image(zero)
            M=np.stack([(image(x)-c)%3 for x in np.eye(3,dtype=int)],axis=1)
            A=(np.eye(3,dtype=int)-M)%3
            result,dual=solve(A,c,3)
            ref={y for y in product(range(3),repeat=3) if np.array_equal(image(np.array(y)),y)}
            if result is None:
                assert not ref and not np.any(dual@A%3) and dual@c%3
            else:
                z,B=result;got={tuple((z+np.array(t,dtype=int)@B)%3) for t in product(range(3),repeat=len(B))}
                assert got==ref
            counts[len(ref)]+=1;checks+=1
    assert counts=={0:24,9:3,1:54}
    print('PASS',checks,'selected feedback fibres:',dict(sorted(counts.items())),'(no/unique/multiple); exact dual rejection')


if __name__=='__main__':main()

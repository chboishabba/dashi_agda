# Strict controls and finite arithmetic regression for PNPOriginalParityEscapeExact.
import json,random,itertools,functools,operator
from pathlib import Path
from check_pnp_bidi_star_projection_20261215 import contract,verify,bits,ids
from check_pnp_bidi_star_transport_20261215 import lift,solve,replay
P=Path(__file__).resolve().parent
NEG=[[5,4,1],[4,10,5],[2,4,8],[0,3,1],[8,7,10],[2,8,11],[3,5,7],[11,0,6],[9,6,0],[3,5,9],[7,1,2],[6,8,11],[2,9,10],[1,11,3],[9,0,10],[6,4,7]]
POS=[[16,15,11],[17,5,4],[9,0,11],[11,3,17],[3,1,10],[9,6,13],[1,15,16],[0,9,5],[0,6,1],[10,14,15],[4,15,8],[2,0,8],[2,15,5],[2,16,15],[16,7,2],[7,13,1],[11,1,5],[5,8,15],[2,5,11],[14,16,1],[9,10,12],[4,13,1],[2,12,11],[14,2,6],[13,1,8],[8,11,13],[12,7,3],[1,7,9],[2,9,16],[8,10,2],[10,0,13],[13,7,9],[10,9,14],[17,4,16],[11,10,13],[8,11,5]]

def all_covers(C,n):
    # Complete exact source oracle, independent of affine projection.
    S=list(map(set,C));post=[{j for j,c in enumerate(S) if r in c} for r in range(n)];out=[];nodes=0
    def go(U,A,Y):
        nonlocal nodes
        nodes+=1
        if not U:out.append(frozenset(Y));return
        r=min(U,key=lambda r:len(post[r]&A))
        for j in sorted(post[r]&A):go(U-S[j],{k for k in A if not S[k]&S[j]},Y+[j])
    go(set(range(n)),set(range(len(C))),[]);return out,nodes

def strict():
    out={};rng=random.Random(3691597)
    for name,C,n in [('negative',NEG,12),('positive',POS,18)]:
        U=(1<<n)-1;A=(1<<len(C))-1;full,nodes=all_covers(C,n);ds,es,ts=contract(C,n,U,A,'star',n);dp,ep,tp=contract(C,n,U,A,'pair',n)
        assert all(not dp&bits(W) for W in full);checks=verify(C,n,U,A,dp,ep);assert (ds.bit_count(),dp.bit_count())==((15,16) if name=='negative' else (0,23));assert bool(full)==(name=='positive')
        z=solve(C,n,range(len(C)),mode='transport',cap=10000);v=replay(C,n,range(len(C)),z);assert z['status']==('WITNESS' if full else 'REFUSED')
        out[name]=dict(starDeleted=ds.bit_count(),pairDeleted=tp['pairDeleted'],fullCovers=[sorted(W) for W in full],oracleNodes=nodes,normalChecks=checks,solverNodes=z['T']['nodes'],witness=z['witness'])
        if name=='negative':
            parity_points=[]
            for b in range(1<<len(C)):
                if functools.reduce(operator.xor,(bits(C[j]) for j in ids(b)),0)==U:parity_points.append(b)
            assert len(parity_points)==16 and all(any((b&bits(k for k,c in enumerate(C) if r in c))==1<<j for b in parity_points) for r in range(n) for j,c in enumerate(C) if r in c)
            out[name]['parityPoints']=len(parity_points);out[name]['allOneHotSupported']=True
        else:
            probes=implications=0
            for _ in range(128):
                W=rng.choice(full);prefix=rng.sample(sorted(W),rng.randrange(len(W)+1));paid=set(r for j in prefix for r in C[j]);U=bits(set(range(n))-paid);A=bits(j for j,c in enumerate(C) if not set(c)&paid and rng.randrange(5))
                dead,E,_=contract(C,n,U,A,'pair',n);verify(C,n,U,A,dead,E)
                for e in E:
                    neg,pos=lift(C,U,A,e)
                    for cover in full:assert neg&~bits(cover) or pos&bits(cover);implications+=1
                probes+=1
            out[name]['scopedProbes']=probes;out[name]['globalImplications']=implications
    return out

def arithmetic():
    P=lambda v:functools.reduce(operator.xor,v,0);product=itertools.product;t={'shuffle':0,'transpose':0,'split':0,'escape':0}
    for a,b,c,d in product(range(2),repeat=4):assert ((a^b)^(c^d))==((a^c)^(b^d));t['shuffle']+=1
    for vals in product(range(2),repeat=9):
        M=[vals[i:i+3] for i in range(0,9,3)]
        for rows in product(range(2),repeat=3):
            for cols in product(range(2),repeat=3):
                normal=[P(M[r][c] for r in range(3) if rows[r]) for c in range(3)]
                assert P(normal[c] for c in range(3) if cols[c])==P(P(M[r][c] for c in range(3) if cols[c]) for r in range(3) if rows[r]);t['transpose']+=1
    for v in product(range(2),repeat=6):
        for live in product(range(2),repeat=6):
            inside=P(b for b,a in zip(v,live) if a);outside=P(b for b,a in zip(v,live) if not a);assert P(v)==(inside^outside);t['split']+=1
            if inside!=P(v):assert outside==1 and any(b and not a for a,b in zip(live,v));t['escape']+=1
    return t
if __name__=='__main__':print(json.dumps(dict(strict=strict(),arithmetic=arithmetic())))

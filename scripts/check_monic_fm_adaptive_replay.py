"""Adaptive basis regression on the real persistent solver and original FM columns.
The original-column controls use finite disclosed blocks, not full AP199.
"""
from itertools import product
from random import Random
from tempfile import TemporaryDirectory
from pathlib import Path
from check_monic_fm_adaptive import AdaptiveCoordinates
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_packet_residual import Cancel
from check_monic_fm_direct_packet import PacketSink
from check_monic_fm_persistent import acquire, axpy, dot, tidy


def family(P,centre,power):
    A=P.anchor(centre);g=P.charts[A[0]][1];t=P.charts[A[0]][0].C.t;b=A[1][2][1][t]
    F=tuple((P.phase(A,b+q*(g//5))[1],q) for q in range(-2,3))
    R={}
    for k,q in F:
        key,sign=P.representative((A[0],k))
        if key is not None:R=axpy(R,{key:1},sign*q**power,P.m)
    return A,F,R


def adaptive_check():
    counts=dict(first_touch=0,direct=0,duality=0,checkpoint=0)
    rng=Random(369)
    for m,g,sign in product((5,25,125),(25,125),(1,-1)):
        charts={'x':(Cancel(sign),g)}
        P=AdaptiveCoordinates(m,charts);Q=PacketCoordinates(m,charts)
        A,F,R=family(P,('x',(1,0,((),(0,0),(0,0)))),1)
        B,_,S=family(P,('x',(1,0,((),(1,0),(0,0)))),0)
        assert A!=B
        key=next(iter(S));S={key:1}
        native=axpy(R,S,1,m)
        got=P.row(native)
        assert P.modes[A]=='packet' and P.modes[B]=='raw'
        assert len(got)<=len(native) and len(got)<=len(Q.row(native));counts['first_touch']+=3
        # A subsequently dense or sparse row must not switch the basis.
        before=P.modes.copy()
        for power in (0,1,2,3,4,5,25,125):
            _,F,R=family(P,A,power)
            sink=PacketSink(P,'x',m,1,lambda k:True)
            sink.family(1,power,tuple((k,q) for k,q in F if pow(q,power,m)))
            sink.raw(key[1],1)
            want=P.row(axpy(R,S,1,m))
            assert sink.finish()==want and sink.direct==1 and P.modes==before;counts['direct']+=1
            coords={z:rng.randrange(m) for z in want}
            assert dot(want,coords,m)==dot(axpy(R,S,1,m),P.decode(coords),m);counts['duality']+=1
        # All nonzero original terms are aggregated before selection, including
        # cancellation between polynomial and sparse terms on an undecided block.
        U=AdaptiveCoordinates(m,charts);_,F,R=family(U,A,0)
        sink=PacketSink(U,'x',m,1,lambda k:True)
        sink.family(1,0,F)
        for k,v in list(R.items())[1:]:sink.raw(k[1],-v)
        only={next(iter(R)):next(iter(R.values()))}
        assert sink.finish()==U.row(only) and U.modes[A]=='raw';counts['first_touch']+=1
        # Persist actual charged equations, resume with fresh coordinates.
        # Row 0 observes both kinds; row 1 supplies a separate constraint.
        _,_,R=family(P,A,0);native=axpy(R,S,1,m)
        C={k:{0:v,1:v} for k,v in native.items()}
        # A different anchor with an independent coefficient for positive solve.
        D,_,V=family(P,('x',(1,0,((),(2,0),(0,0)))),0)
        assert D not in (A,B);other=next(iter(V));C[other]={2:1}
        row=lambda r:tidy({k:v.get(r,0) for k,v in C.items()},m)
        col=lambda *k:C.get(k,{})
        for bad in (False,True):
            with TemporaryDirectory() as d:
                path=Path(d)/'checkpoint.json';rhs={0:1,1:2 if bad else 1,2:1}
                T=AdaptiveCoordinates(m,charts)
                first=acquire(col,row,rhs,m,m,coordinate_map=T,max_rounds=1,checkpoint=path,identity='adaptive-test')
                assert first['status']=='UNKNOWN_RESOURCE' and first['rows']==1;counts['checkpoint']+=1
                modes=T.modes.copy();T=AdaptiveCoordinates(m,charts)
                out=acquire(col,row,rhs,m,m,coordinate_map=T,max_rounds=8,checkpoint=path,identity='adaptive-test')
                assert out['status']==('NONMEMBER' if bad else 'MEMBER');counts['checkpoint']+=1
                assert all(T.modes[k]==v for k,v in modes.items());counts['checkpoint']+=1
                if bad:assert out['mark_pair']
                else:assert all(dot(row(r),out['witness'],m)==v for r,v in rhs.items())
                counts['checkpoint']+=1
    print('PASS',sum(counts.values()),counts,'adaptive native/packet and original persistent checkpoint controls')


class OriginalOrbit:
    """Actual midpoint signed permutation; same formula as Midpoint.mirror_key."""
    def __init__(self,O):self.O=O;self.t=len(O.m)
    def mirror_key(self,k):
        n,s,(I,e,a)=k;t=self.t
        J=tuple(i if i<=t else 2*t+n+1-i for i in I)
        sign=(-1)**(n*(n+1)//2+a[t]+int(t in I)+sum(x>y for j,x in enumerate(J) for y in J[j+1:]))
        return (n,s,(tuple(sorted(J)),e[:t]+(-e[t],)+e[t+1:][::-1],a[:t+1]+a[t+1:][::-1])),sign


class OriginalBlock:
    def __init__(self,O):self.C=OriginalOrbit(O)
    def ispair(self,k):return False
    def valid_packet_key(self,k):
        n,s,(I,e,a)=k;t=self.C.t
        return all(e[i] or a[i] or i in I for i in range(t+1,t+1+n))


def original_check():
    from check_monic_fm_bar import Overlap,add
    from check_monic_fm_face_replay import materialize
    counts=dict(columns=0,rows=0,member=0);metrics=[]
    for M,g,N,unit in ((5,5,1,1),(125,5,3,-7)):
        O=Overlap((M,M),({(0,0):5},{(0,0):unit}),0,1,1,N)
        m=5**N;C=OriginalBlock(O);charts={'u':(C,g)}
        Q=PacketCoordinates(m,charts);P=AdaptiveCoordinates(m,charts)
        # One actual odd source block in degree zero, side 1, bar degree 1.
        # q=d+n-side=0; the endpoint sees its signed phase carry.
        anchor=Q.anchor(('u',(1,1,((),(0,0,0,1),(0,0,0,0)))))
        keys=list(Q.block(anchor));assert keys
        cols={}
        for k in keys:
            _,(n,s,l)=k;mirror,sg=C.C.mirror_key(k[1]);F={l:1}
            if mirror!=k[1]:F[mirror[2]]=-sg
            V=materialize(O,g,n,F);R={}
            for j,v in V.items():R=add(R,O.total_column(g,n,s,j),v)
            R=tidy({key:v for key,v in R.items() if C.valid_packet_key(key)},m)
            cols[k]=R;counts['columns']+=1
        labels=sorted({r for V in cols.values() for r in V},key=repr);assert labels
        row=lambda r:tidy({k:V.get(r,0) for k,V in cols.items()},m)
        col=lambda *k:cols.get(k,{})
        # Exact original-column block equation, not a synthetic matrix.
        for r in labels:
            T=AdaptiveCoordinates(m,charts);a=row(r);p=T.row(a);assert len(p)<=len(a)
            w={k:i+1 for i,k in enumerate(p)}
            assert dot(p,w,m)==dot(a,T.decode(w),m);counts['rows']+=1
        mark=next(V for V in cols.values() if V)
        out=acquire(col,row,mark,m,m,coordinate_map=P,max_rounds=32,max_rows=256,max_nnz=20000)
        assert out['status']=='MEMBER';counts['member']+=1
        metrics.append((M,g,N,len(keys),len(labels),out['rows'],out['adaptive_profile']))
        print('actual original block',metrics[-1],flush=True)
    print('PASS',sum(counts.values()),counts,'original FM block controls (not full marked problem)')

if __name__=='__main__':adaptive_check();original_check()

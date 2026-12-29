"""Exact packet polynomial closure and multi-depth persistent coordinate controls.
Uses the actual packet adapter and persistent solver with synthetic midpoint charts.
No Fontaine-Messing original-row or AP199 acceptance claim.
"""
from itertools import product
from random import Random
from pathlib import Path
from tempfile import TemporaryDirectory
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_persistent import acquire, dot, tidy


def polynomial_row(power, m):
    """Coefficients on (M0,M1,M2,R-,R+) for sum q**power v_q."""
    if power < 0: raise ValueError('nonnegative power required')
    # q^5=5q^3-4q on the original five nodes. Reduce X^power
    # by the monic polynomial using binary exponentiation.
    def mul(a,b):
        c=[0]*9
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%m
        for j in range(8,4,-1):
            c[j-2]=(c[j-2]+5*c[j])%m
            c[j-4]=(c[j-4]-4*c[j])%m
        return c[:5]
    a=[1,0,0,0,0];b=[0,1,0,0,0]
    while power:
        if power&1:a=mul(a,b)
        power//=2;b=mul(b,b)
    A,B,C,D,E=a
    return tuple(x%m for x in (A,B+D,C+E,-6*D+12*E,6*D+12*E))


class Chart:
    t=0
    def __init__(self,s):self.s=s
    def mirror_key(self,k):
        n,s,(I,e,a)=k
        return (n,s,(I,(-e[0],1-e[1]) if n else (-e[0],e[1]),a)),self.s

class Cancel:
    def __init__(self,s,blocked=None):self.C=Chart(s);self.blocked=blocked
    def ispair(self,k):return k==self.blocked
    def valid_packet_key(self,k):return True


def check():
    rng=Random(369);checks=0;families=0;replays=0
    for m in (5,25,125):
        for v in (product(range(5),repeat=5) if m==5 else (tuple(rng.randrange(m) for _ in range(5)) for _ in range(500))):
            y=tuple(sum(q**j*a for q,a in zip(range(-2,3),v))%m for j in range(3))+(v[0],v[4])
            for k in (0,1,2,3,4,5,6,9,25,125,3**16+1):
                assert sum(a*b for a,b in zip(polynomial_row(k,m),y))%m==sum(pow(q,k,m)*a for q,a in zip(range(-2,3),v))%m;checks+=1
        assert polynomial_row(3,m)==(0,1,0,(-6)%m,6%m)
        assert polynomial_row(4,m)==(0,0,1,12%m,12%m);checks+=2
    for m,g,sgn in product((5,25,125),(5,25,125),(1,-1)):
        P=PacketCoordinates(m,{'x':(Cancel(sgn),g)})
        keys=set()
        for n in (0,1):
            for a in range(-(g//2),g//2+1):
                k,_=P.representative(('x',(n,0,((),(a,0),(0,0)))))
                if k is not None:keys.add(k)
        keys=sorted(keys,key=repr);coords=sorted({j for k in keys for j in P.layout(k)},key=repr)
        assert len(coords)==len(keys);checks+=1
        for _ in range(12):
            x={k:rng.randrange(m) for k in keys};y={}
            for A in {P.anchor(k) for k in keys}:
                g0=g//5;phase=A[1][2][1][0];raw=[]
                for q in range(-2,3):
                    k,s=P.representative(P.phase(A,phase+q*g0));raw.append(s*x.get(k,0)%m if k else 0)
                vals={f'M{j}':sum(q**j*v for q,v in zip(range(-2,3),raw)) for j in range(3)}|{'R-':raw[0],'R+':raw[4]}
                for key in {z for f in P.block(A).values() for z in f}:
                    y[key]=vals[key[2]]%m
                families+=1
            assert P.decode(y)==tidy(x,m);checks+=1
            row={k:rng.randrange(m) for k in keys};assert dot(row,x,m)==dot(P.row(row),y,m);checks+=1
        # A partially unavailable packet must fall back as a whole.
        block=next(iter(P.block(P.anchor(keys[0]))));Q=PacketCoordinates(m,{'x':(Cancel(sgn,block[1]),g)})
        A=Q.anchor(block)
        assert not Q.block(A);checks+=1
        for k in P.block(P.anchor(block)):
            if k!=block:assert Q.layout(k)=={('raw',k):1};checks+=1
    # The actual row transform must cancel the residual coefficients of
    # quadratic consumers, but cubic/quartic consumers reactivate them.
    P=PacketCoordinates(125,{'x':(Cancel(1),25)})
    A=P.anchor(('x',(1,0,((),(1,0),(0,0)))))
    phase=A[1][2][1][0]
    for power in range(9):
        a={}
        for q in range(-2,3):
            k,s=P.representative(P.phase(A,phase+5*q));a[k]=s*q**power
        names=('M0','M1','M2','R-','R+')
        assert P.row(a)==tidy({('packet',A,n):v for n,v in zip(names,polynomial_row(power,125))},125);checks+=1
    # Checkpoint mode binding and fail-closed resource limit on the real solver.
    with TemporaryDirectory() as d:
        P=PacketCoordinates(125,{'x':(Cancel(1),5)})
        key=('x',(0,0,((),(-2,0),(0,0))))
        C={key:{0:25,1:25}}
        # Complete packet support is present in the ambient variables, even
        # when some forward columns vanish; those columns replay as zero.
        col=lambda *k:C.get(k,{})
        row=lambda r:{k:a.get(r,0) for k,a in C.items()}
        for b in (25,50):
            p=Path(d)/str(b);rhs={0:25,1:b}
            result=acquire(col,row,rhs,125,5,coordinate_map=P,max_rounds=1,max_nnz=1,checkpoint=p,identity='actual-code-fixture')
            assert result['status']=='UNKNOWN_RESOURCE';checks+=1
            try:acquire(col,row,rhs,125,5,checkpoint=p,identity='actual-code-fixture')
            except AssertionError:checks+=1
            else:raise AssertionError('raw mode accepted packet checkpoint')
            result=acquire(col,row,rhs,125,5,coordinate_map=P,max_rounds=8,checkpoint=p,identity='actual-code-fixture')
            assert result['status']==('MEMBER' if b==25 else 'NONMEMBER');checks+=1;replays+=1
            assert result['packet_profile']['original']['residual_terms']>0;checks+=1
    print('PASS',checks,'polynomial, multi-depth, fallback and checkpoint checks;',families,'packet round trips;',replays,'cap-resume replays')

if __name__=='__main__':check()

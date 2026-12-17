"""Original finite FM packet qualification, not an AP199 decision.
Uses the actual monic bar, mixed precision, midpoint and persistent owners.
Keep the legacy transpose as the independent row comparator.
"""
from random import Random
from time import monotonic
from check_monic_fm_fibres import Mixed,diff,chart,shapes,nondegenerate,clean
from check_monic_fm_midpoint import Midpoint,odd_receiver,OddCancel
from check_monic_fm_phase_tensor import PhaseTensor
from check_monic_fm_pullback import Pullback
from check_monic_fm_bar import add
from check_monic_fm_log_phase import balanced_carry
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_direct_packet import terminal_istar
from check_monic_fm_direct_packet_actual import check as original_gate


def sample_rows(O,g,d,count,rng):
    ss=list(shapes(O,g,d));t=len(O.m)
    for _ in range(count):
        n,s,I,a=rng.choice(ss);A=O.chart(g,n)
        e=tuple(rng.randrange(m) for m in A.m)
        e=e[:t]+(balanced_carry(e[t],g)[0],)+e[t+1:]
        if nondegenerate(O,n,(I,e,a)):yield n,s,(I,e,a)


def tensor_check():
    rng=Random(369)
    counts={'phi':0,'rho':0,'nonempty_phi':0,'nonempty_rho':0}
    for M,N,g,h in ((1,1,5,1),(5,1,5,5),(5,1,5,1),(25,2,25,5)):
        O=chart(M,N);C=Midpoint(O,g);D=Midpoint(O,h)
        P=Pullback(O);Q=Pullback(O,include_phi=False);T=PhaseTensor(O)
        for d in (0,1):
            for row in sample_rows(O,g,d+1,12,rng):
                F={row:1};expected=C.decode_star(P.dstar(g,d,C.encode_star(F)))
                part=T.star(g,g,d,F,'phi')
                got=clean(O,add(C.decode_star(Q.dstar(g,d,C.encode_star(F))),part))
                assert got==expected,('phi',M,N,g,d,row,got,expected)
                counts['phi']+=1;counts['nonempty_phi']+=bool(part)
            for row in sample_rows(O,h,d,12,rng):
                F={row:1};expected=C.decode_star(P.rstar(g,h,d,D.encode_star(F)))
                got=T.row(g,h,d,row,'rho')
                assert got==expected,('rho',M,N,g,h,d,row,got,expected)
                counts['rho']+=1;counts['nonempty_rho']+=bool(got)
        print('tensor checkpoint',M,N,g,h,counts,flush=True)
    assert counts=={'phi':94,'rho':60,'nonempty_phi':62,'nonempty_rho':57}
    print('PASS tensor',counts,flush=True)


def activated_terminal_check():
    for M,N,g in ((25,2,5),(125,3,5)):
        O=chart(M,N);C=OddCancel(O,g,M,True);Z=OddCancel(O,g,M,False)
        P=PacketCoordinates(M,{'u':(C,g)});A=O.chart(g,0);t=C.C.t
        k=(0,0,((),A.z,A.unitvec(t,3)));F=C.C.encode_star({k:1})
        got=terminal_istar(C,0,F,P,'u',1)
        expected=P.row({('u',z):v for z,v in Z.istar(0,F).items()})
        assert got==expected and P.direct_families>0
        print('PASS original terminal',M,g,len(got),P.direct_families,P.fallback_families,flush=True)


def mixed_check():
    X=Mixed(25,25,5);Y=odd_receiver(X,tensor_phase=True,packet_persistent=True,direct_packet=True)
    Z=odd_receiver(X);P=PacketCoordinates(X.M,{'x':(Y.S,X.G),'u':(Y.T,X.h)})
    counts=0
    for owner,C,O,g,d in [('u',Y.T,X.T,X.h,0),('x',Y.S,X.S,X.G,1)]:
        for n,s,I,a in shapes(O,g,d):
            if n!=0:continue
            A=O.chart(g,n);e=list(A.z);e[C.C.t]=1
            key,_=P.representative((owner,(n,s,(I,tuple(e),a))))
            if key is None or C.ispair(key[1]) or not C.valid_packet_key(key[1]):continue
            V=Y.column(*key)
            if not V:continue
            row=next(iter(V));expected=Z.row(row)
            assert Y.row(row)==expected
            assert Y.packet_row(row,P)==P.row(expected);counts+=2
            break
        else:raise AssertionError('missing original mixed control')
    assert counts==4
    print('PASS mixed precision rows',counts,flush=True)


def derivative_check():
    rng=Random(369);checks=nonempty=0
    for M,N,g,h in ((1,1,5,1),(5,1,5,5),(5,1,5,1),(25,2,25,5)):
        O=chart(M,N);C=Midpoint(O,g);P=Pullback(O);T=PhaseTensor(O)
        for d in (0,1):
            for row in sample_rows(O,g,d+1,12,rng):
                F={row:1};raw=P.dstar(g,d,C.encode_star(F))
                # Same bar degree and fibre side select exactly de Rham.
                raw={k:v for k,v in raw.items() if k[:2]==row[:2]}
                want=C.decode_star(raw);got=T.derivative_row(g,d,row)
                assert got==want,(M,N,g,row,got,want)
                checks+=1;nonempty+=bool(got)
            list(sample_rows(O,h,d,12,rng))
        print('PASS derivative checkpoint',M,N,g,checks,nonempty,flush=True)
    assert (checks,nonempty)==(94,72)
    print('PASS derivative rows',checks,nonempty,flush=True)


def face_check():
    rng=Random(369);checks=nonempty=0
    for M,N,g in ((1,1,5),(5,1,5),(25,2,25)):
        O=chart(M,N);C=Midpoint(O,g);P=Pullback(O);T=PhaseTensor(O)
        for d in (0,1):
            for row in sample_rows(O,g,d+1,16,rng):
                F={row:1};raw=P.dstar(g,d,C.encode_star(F))
                raw_face={k:v for k,v in raw.items() if k[0]==row[0]+1 and k[1]==row[1]}
                want=C.decode_star(raw_face);got=T.face.star(g,d,F)
                assert got==want,(M,N,g,row,got,want)
                assert clean(O,add(T.other_star(g,d,F),T.star(g,g,d,F,'phi')))==C.decode_star(raw)
                checks+=2;nonempty+=bool(got)
        print('PASS face checkpoint',M,N,g,checks,nonempty,flush=True)
    assert checks and nonempty


def adaptive_batch_check():
    from check_monic_fm_midpoint import EquivariantMixed,EqPullback
    rng=Random(369);checks=0
    for M,G,h in ((5,5,5),(25,25,5)):
        X=Mixed(M,G,h);E=EquivariantMixed(X)
        B=EqPullback(E,True,True);A=EqPullback(E,False)
        for row in sample_rows(E.T,h,1,6,rng):
            b=E.TC.encode_star({row:1});mirror=E.TC.reverse_star(b)
            for v in (b,clean(E.T,add(b,mirror)),clean(E.T,add(b,mirror,-1))):
                F={(1,k):w for k,w in v.items()}
                assert B.transpose(F)==A.transpose(F);checks+=1
            if M!=h:
                F={(1,k):h*w%M for k,w in b.items()}
                assert B.transpose(F)==A.transpose(F);checks+=1
        assert B.batch_stats.get('odd_reuse',0)
        print('PASS original mixed batch',M,G,h,B.batch_stats,flush=True)
    X=Mixed(5,5,5);Y=odd_receiver(X,adaptive_packet=True);C=Y.T;O=X.T
    for n,s,I,a in shapes(O,X.h,0):
        if n!=0:continue
        A=O.chart(X.h,n);e=list(A.z);e[C.C.t]=1
        k=(n,s,(I,tuple(e),a));l,sg=C.C.mirror_key(k);k=min(k,l)
        if C.ispair(k) or (k==l and sg==1) or not C.valid_packet_key(k):continue
        mark=diff(O,X.h,C.include(0,{k:1}))
        if not mark:continue
        out=Y.solve(mark,max_rows=12,max_rounds=8,max_nnz=20000)
        assert out['status']=='MEMBER' and out['original_witness'];break
    else:raise AssertionError('missing original adaptive boundary')
    print('PASS',checks,'complete mixed transpose comparisons and original adaptive MEMBER',flush=True)


if __name__=='__main__':
    start=monotonic();original_gate();tensor_check();activated_terminal_check();mixed_check();derivative_check();face_check();adaptive_batch_check()
    print('PASS original finite qualification; seconds',round(monotonic()-start,3),flush=True)

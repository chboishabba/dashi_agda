"""Original FM acceptance gate. Run locally with complete source dependencies."""
from check_monic_fm_fibres import Mixed,shapes,diff
from check_monic_fm_midpoint import odd_receiver
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_persistent import tidy


def check():
    X=Mixed(5,5,5)
    Y=odd_receiver(X,tensor_phase=True,packet_persistent=True,direct_packet=True)
    Z=odd_receiver(X)
    P=PacketCoordinates(X.M,{'x':(Y.S,X.G),'u':(Y.T,X.h)})
    checks=0;mark=None
    for owner,C,O,g,d in [('x',Y.S,X.S,X.G,1),('u',Y.T,X.T,X.h,0)]:
        count=0
        for n,s,I,a in shapes(O,g,d):
            A=O.chart(g,n);e=list(A.z);e[C.C.t]=1
            if n:e[-1]=1
            k,_=P.representative((owner,(n,s,(I,tuple(e),a))))
            if k is None or C.ispair(k[1]) or not C.valid_packet_key(k[1]):continue
            for row,v in Y.column(*k).items():
                assert Y.row(row)==Z.row(row),'tensor vs original'
                assert Y.packet_row(row,P)==P.row(Z.row(row)),'direct vs expanded'
                checks+=2;count+=1
                if count>=4:break
            if owner=='u' and mark is None:
                candidate=diff(O,g,C.include(0,{k[1]:1}))
                if candidate:mark=candidate
            if count>=4:break
        assert count
    assert mark
    out=Y.solve(mark,max_rows=12,max_rounds=8,max_nnz=20000)
    assert out['status']=='MEMBER' and out['original_witness']
    print('PASS',checks,'original terminal row comparisons; produced-boundary MEMBER',out['direct_families'],out['fallback_families'])

if __name__=='__main__':check()

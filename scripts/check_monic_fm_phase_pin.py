"""Compare pinned and legacy original pullbacks. Run locally, no CI."""
from check_monic_fm_pullback import Pullback, MixedPullback, phase_exponents, all_keys
from check_monic_fm_fibres import chart, Mixed, diff, restrict, shapes, nondegenerate
from random import Random

def check():
    checks=0
    for g in (1,5,25,125):
        for h,k in ((g,5),(max(1,g//5),1)):
            for shift in range(2*h+1):
                for b in range(h):
                    assert list(phase_exponents(k,shift,b,h,0,g-1))==[a for a in range(g) if (k*a+shift-b)%h==0]
                    checks+=1
    O=chart(2,1,J=3)
    A=Pullback(O);B=Pullback(O,phase_pin=True)
    for d in (0,1):
        for row in all_keys(O,5,d+1):
            assert A.drow(5,d,row)==B.drow(5,d,row);checks+=1
        for row in all_keys(O,1,d):
            assert A.rrow(5,1,d,row)==B.rrow(5,1,d,row);checks+=1
    X=Mixed(25,5,5);A=MixedPullback(X);B=MixedPullback(X,phase_pin=True)
    for owner,O,g,d in [('x',X.S,X.G,1),('u',X.T,X.h,0)]:
        for n,s,I,a in list(shapes(O,g,d))[:8]:
            C=O.chart(g,n);k=(n,s,(I,tuple(min(1,m-1) for m in C.m),a))
            if not nondegenerate(O,n,k[2]):continue
            for row,v in list(X.column(owner,k).items())[:2]:
                assert A.row(row)==B.row(row)
                assert B.row(row).get((owner,k),0)%X.M==v%X.M;checks+=2
    print('PASS',checks,'phase-pin and original complete row controls')

if __name__=='__main__':check()

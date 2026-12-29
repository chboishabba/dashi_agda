"""Terminal packet transpose for the existing centered odd FM receiver.
Only the final retained transpose is fused; inner homotopy and face rows
keep their original implementation. No residual or certificate is dropped.
"""
from check_monic_fm_packet_residual import polynomial_row
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_persistent import axpy, tidy


class PacketSink:
    def __init__(self,P,owner,native,scale,keep):
        if scale*native%P.m:raise ValueError('incompatible coefficient inclusion')
        self.P=P;self.owner=owner;self.native=native;self.scale=scale;self.keep=keep
        self.out={};self.direct=0;self.fallback=0;self.native_pending={}

    def add(self,k,v):
        t=(self.out.get(k,0)+v)%self.P.m
        if t:self.out[k]=t
        else:self.out.pop(k,None)

    def raw(self,k,v):
        if not v%self.native or not self.keep(k):return
        key,sign=self.P.representative((self.owner,k))
        if key is None:return
        if getattr(self.P,'adaptive',False):
            t=(self.native_pending.get(key,0)+self.scale*v*sign)%self.P.m
            if t:self.native_pending[key]=t
            else:self.native_pending.pop(key,None)
        else:
            for z,c in self.P.layout(key).items():self.add(z,self.scale*v*sign*c)

    def sparse(self,F,c=1):
        for k,v in F.items():self.raw(k,c*v)

    def family(self,c,power,family):
        P=self.P;family=tuple(family);c%=self.native
        if not c or not family:return
        C,g=P.charts[self.owner];t=C.C.t
        if g%5==0:
            step=g//5;k,q=family[0];key=(self.owner,k)
            centre=P.phase(key,k[2][1][t]-q*step)
            expected={P.phase(centre,centre[1][2][1][t]+r*step)[1]:r for r in range(-2,3)}
            required={k:r for k,r in expected.items() if pow(r,power,self.native)}
            A=P.anchor(centre)
            if (len(family)==len(required) and dict(family)==required and A is not None
                and all(self.keep(k) for k in expected) and getattr(P,'can_fuse',lambda a:True)(A) and P.block(A)):
                # The input may use the opposite mirror family. Transport
                # q->-q and the ORIGINAL signed orbit before evaluating.
                mirror,s=P.mirror(centre)
                if centre!=A:
                    if mirror!=A:raise ArithmeticError('noncanonical family centre')
                    c*=(-s)*(-1)**power
                mirror,s=P.mirror(A)
                a,b,d,u,v=polynomial_row(power,P.m)
                if mirror==A:
                    coeff={'M1':b,'R+':v-u} if s==1 else {'M0':a,'M2':d,'R+':v+u}
                else:coeff={'M0':a,'M1':b,'M2':d,'R-':u,'R+':v}
                for name,value in coeff.items():self.add(('packet',A,name),self.scale*c*value)
                self.direct+=1;return
        # Exact fallback, including singleton precision edges or incomplete
        # normalized families. No intermediate original sparse row required.
        self.fallback+=1
        for k,q in family:self.raw(k,c*pow(q,power,self.native))

    def finish(self):
        if self.native_pending:
            self.out=axpy(self.out,self.P.row(self.native_pending),1,self.P.m)
            self.native_pending={}
        return self.out


def terminal_istar(C,j,F,P,owner,scale):
    """q Ps = q (1 - ds Hs), since q Hs=0 for the original Cancel.
    C.other_ds and C.tensor are the established centered transpose factors.
    """
    f=C.C.decode_star(F)
    sink=PacketSink(P,owner,C.mod,scale,lambda k:not C.ispair(k) and C.valid_packet_key(k))
    sink.sparse(f)
    h=C.B.Hs(j,f)
    sink.sparse(C.other_ds(j,h),-1)
    for row,v in h.items():
        for c,power,family in C.tensor.packets(C.C.g,C.C.g,j,row,'phi'):
            sink.family(-v*c,power,family)
        can=C.can_term(row)
        if can is not None:sink.raw(can,v)
    P.direct_families=getattr(P,'direct_families',0)+sink.direct
    P.fallback_families=getattr(P,'fallback_families',0)+sink.fallback
    return sink.finish()


def check():
    from check_monic_fm_packet_residual import Chart,Cancel
    from random import Random
    from itertools import product
    rng=Random(369);checks=direct=fallback=0
    for m,g,s,scale in product((5,25,125),(5,25,125),(1,-1),(1,5)):
        native=m//scale
        if native<5:continue
        C=Cancel(s);P=PacketCoordinates(m,{'x':(C,g)})
        for n in (0,1):
            for centre in range(-(g//5//2),g//5//2+1):
                for side in (0,1) if n else (0,):
                    raw=[(('x',(n,0,((),(centre+q*(g//5),side),(0,0))))[1],q) for q in range(-2,3)]
                    for power in (0,1,2,3,4,5,10,125):
                        c=rng.randrange(1,native)
                        for partial in (False,True):
                            family=[(k,q) for k,q in raw if pow(q,power,native)]
                            if partial:family=family[:-1]
                            sink=PacketSink(P,'x',native,scale,lambda k:True)
                            sink.family(c,power,family)
                            want={}
                            for k,q in family:
                                key,sign=P.representative(('x',k))
                                if key is not None:want=axpy(want,P.layout(key),scale*c*sign*pow(q,power,native),m)
                            assert sink.out==want,(m,g,s,centre,power,partial,sink.out,want)
                            checks+=1;direct+=sink.direct;fallback+=sink.fallback
        # Partial q projection, not just partial input support.
        raw=[((1,0,((),(q*(g//5),0),(0,0))),q) for q in range(-2,3)]
        blocked=raw[0][0];sink=PacketSink(P,'x',native,scale,lambda k:k!=blocked)
        sink.family(1,0,raw);want={}
        for k,q in raw[1:]:
            key,sign=P.representative(('x',k))
            if key is not None:want=axpy(want,P.layout(key),scale*sign,m)
        assert sink.out==want and sink.fallback==1;checks+=1;fallback+=1
    print('PASS',checks,'direct family comparisons;',direct,'closed packets;',fallback,'fallback packets')

def terminal_check():
    # Independent terminal algebra fixture with paired side-0/side-1 tail.
    # It exercises the exact terminal identity, not the original FM charts.
    from check_monic_fm_packet_residual import Chart,Cancel
    from random import Random
    from check_monic_fm_adaptive import AdaptiveCoordinates
    rng=Random(369);checks=adaptive_checks=0
    for m in (5,25,125):
        for sign in (1,-1):
            class C0(Chart):
                g=5
                def decode_star(self,F):return F
            class C1(Cancel):
                def __init__(self):self.C=C0(sign);self.mod=m
                def ispair(self,k):return k[2][1][1]==2
                def can_term(self,row):return None
            C=C1();P=PacketCoordinates(m,{'x':(C,5)});A=AdaptiveCoordinates(m,{'x':(C,5)})
            low=(1,0,((),(0,2),(0,0)));high=(1,1,low[2])
            family=tuple(((1,0,((),(q,0),(0,0))),q) for q in range(-2,3))
            for power in range(6):
                for _ in range(15):
                    c=rng.randrange(m);v=rng.randrange(m)
                    class Tensor:
                        def packets(self,g,h,j,row,kind):
                            assert row==high
                            yield c,power,tuple((k,q) for k,q in family if pow(q,power,m))
                    class B:
                        def Hs(self,j,F):return {high:-F[low]%m} if F.get(low,0) else {}
                    C.tensor=Tensor();C.B=B();C.other_ds=lambda j,F:{low:-F.get(high,0)}
                    f={low:v,family[0][0]:rng.randrange(m)}
                    # Full unprojected Ps: f-Hs ds f-ds Hs f. The middle
                    # term is deliberately nonzero and paired, hence killed.
                    h=C.B.Hs(1,f);middle={high:7};ds=C.other_ds(1,h)
                    for k,q in family:ds[k]=ds.get(k,0)+h.get(high,0)*c*q**power
                    full=axpy(axpy(f,middle,-1,m),ds,-1,m)
                    want={}
                    for k,value in full.items():
                        if C.ispair(k):continue
                        key,sgn=P.representative(('x',k))
                        if key is not None:want=axpy(want,P.layout(key),sgn*value,m)
                    assert terminal_istar(C,1,f,P,'x',1)==want;checks+=1
                    native={}
                    for k,value in full.items():
                        if C.ispair(k):continue
                        key,sgn=P.representative(('x',k))
                        if key is not None:native=axpy(native,{key:sgn},value,m)
                    got=terminal_istar(C,1,f,A,'x',1)
                    assert got==A.row(native);adaptive_checks+=1
    print('PASS',checks,'terminal retained transpose identity fixtures;',adaptive_checks,'adaptive terminal fixtures')

if __name__=='__main__':check();terminal_check()

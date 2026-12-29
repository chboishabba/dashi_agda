"""Invertible five-child moment/residual coordinates for persistent FM acquisition.
Reuse the original midpoint signed orbit and PersistentFibre solver.
No deleted residuals, no new field assumptions, no certified AP199 decision.
"""
from functools import lru_cache
from check_monic_fm_persistent import tidy, axpy, dot

class PacketCoordinates:
    def __init__(self,mod,charts):
        # owner -> (OddCancel, root order)
        if mod%2==0:raise ValueError('2 must be a unit')
        self.m=mod;self.charts=charts
        self.half=pow(2,-1,mod)
        self.packet_blocks=0;self.self_blocks=0;self.fallback_blocks=0

    def phase(self,key,a):
        owner,(n,s,(I,e,b))=key
        t=self.charts[owner][0].C.t
        return owner,(n,s,(I,e[:t]+(a,)+e[t+1:],b))

    def mirror(self,key):
        owner,k=key;l,s=self.charts[owner][0].C.mirror_key(k)
        return (owner,l),s

    def representative(self,key):
        l,s=self.mirror(key)
        if key==l and s==1:return None,0
        return (key,1) if key<=l else (l,-s)

    def anchor(self,key):
        owner,(_,_,(_,e,_))=key;C,g=self.charts[owner];t=C.C.t
        if g%5:return None
        step=g//5
        if not step%2:raise ValueError('odd phase order required')
        a=(e[t]+step//2)%step-step//2
        k=self.phase(key,a);l,_=self.mirror(k)
        return min(k,l)

    @lru_cache(maxsize=4096)
    def block(self,anchor):
        owner,(_,_,(_,e,_))=anchor;C,g=self.charts[owner];t=C.C.t
        step=g//5;a=e[t];l,s=self.mirror(anchor);half=self.half
        raw=[self.phase(anchor,a+q*step) for q in range(-2,3)]
        reps=[self.representative(k) for k in raw]
        # A block is only legal when all its surviving original coordinates
        # belong to the existing retained odd presentation.
        if any(C.ispair(k[1]) or not C.valid_packet_key(k[1])
               for k,_ in reps if k is not None):
            self.fallback_blocks+=1;return {}
        self_packet=l==anchor
        if self_packet:
            self.self_blocks+=1
            if s==1:
                # v[-q]=-v[q], v[0]=0. Keep M1 and v[2].
                forms=[{'R+':-1},{'M1':-half,'R+':2},{},
                       {'M1':half,'R+':-2},{'R+':1}]
            else:
                # v[-q]=v[q]. Keep M0,M2 and v[2].
                forms=[{'R+':1},{'M2':half,'R+':-4},
                       {'M0':1,'M2':-1,'R+':6},
                       {'M2':half,'R+':-4},{'R+':1}]
        else:
            self.packet_blocks+=1
            forms=[{'R-':1},{'M1':-half,'M2':half,'R-':-3,'R+':-1},
                   {'M0':1,'M2':-1,'R-':3,'R+':3},
                   {'M1':half,'M2':half,'R-':-1,'R+':-3},{'R+':1}]
        out={}
        for (key,sgn),f in zip(reps,forms):
            if key is None:
                if f:raise ArithmeticError('even fixed point supplied nonzero form')
                continue
            row=tidy({('packet',anchor,j):sgn*v for j,v in f.items()},self.m)
            if key in out and out[key]!=row:raise ArithmeticError('orbit packet collision')
            out[key]=row
        if len(out)!=(2 if self_packet and s==1 else 3 if self_packet else 5):
            raise ArithmeticError('unexpected packet cardinality')
        return out

    def layout(self,key):
        if self.representative(key)!=(key,1):raise ValueError('noncanonical odd coordinate')
        a=self.anchor(key)
        if a is not None:
            B=self.block(a)
            if B:
                if key not in B:raise ArithmeticError('inconsistent packet partition')
                return B[key]
        return {('raw',key):1}

    def column(self,key):
        if key[0]=='raw':return {key[1]:1}
        if key[0]!='packet':raise ValueError('unknown coordinate')
        return {k:r[key] for k,r in self.block(key[1]).items() if key in r}

    def row(self,row):
        out={}
        for k,v in row.items():out=axpy(out,self.layout(k),v,self.m)
        return out

    def decode(self,w):
        out={}
        for k,v in w.items():out=axpy(out,self.column(k),v,self.m)
        return out

def acquire_packets(acquire,column,row,rhs,mod,h,coordinates,direct_packet_row=None,**limits):
    # Solve A B y = b. B is an invertible change of source coordinates.
    # Existing Howell pivots, annihilator rows and row charges are unchanged.
    def packet_column(*key):
        out={}
        for k,v in coordinates.column(key).items():
            out=axpy(out,column(*k),v,mod)
        return out
    def packet_row(k):
        return coordinates.row(row(k)) if direct_packet_row is None else direct_packet_row(k,coordinates)
    if limits.get('identity') is not None:
        mode='direct-terminal-v1' if direct_packet_row else 'moment-residual-v1'
        if getattr(coordinates,'adaptive',False):mode='adaptive-'+mode
        limits['identity']=[mode,limits['identity']]
    if getattr(coordinates,'adaptive',False):limits['restore_coordinates']=coordinates.restore
    out=acquire(packet_column,packet_row,rhs,mod,h,packet_metrics=True,**limits)
    if out['status']=='MEMBER':
        w=coordinates.decode(out['witness']);res=tidy(rhs,mod)
        for k,v in w.items():res=axpy(res,column(*k),-v,mod)
        if res:raise ArithmeticError('original packet witness replay failed')
        out['packet_witness']=out['witness'];out['witness']=w
    elif out['status']=='NONMEMBER':
        cert=out['certificate'];total={};cols=set()
        for k,v in cert.items():
            a=tidy(row(k),mod);cols.update(a);total=axpy(total,a,v,mod)
        if total or not dot(rhs,cert,mod):
            raise ArithmeticError('original packet separator reverse replay failed')
        if any(dot(column(*k),cert,mod) for k in cols):
            raise ArithmeticError('original packet separator forward replay failed')
    out['packet_blocks_built']=coordinates.packet_blocks
    out['self_blocks_built']=coordinates.self_blocks
    out['fallback_blocks_built']=coordinates.fallback_blocks
    out['direct_families']=getattr(coordinates,'direct_families',0)
    out['fallback_families']=getattr(coordinates,'fallback_families',0)
    if getattr(coordinates,'adaptive',False):out['adaptive_profile']=coordinates.report()
    return out

def check():
    # Standalone original persistent solver + synthetic signed midpoint layout.
    # Actual FM integration is a separate acceptance check.
    from check_monic_fm_persistent import acquire
    from random import Random
    from tempfile import TemporaryDirectory
    from pathlib import Path
    from itertools import product
    class Chart:
        t=0
        def __init__(self,s):self.s=s
        def mirror_key(self,k):
            n,s,(I,e,a)=k
            return (n,s,(I,(-e[0],1-e[1]) if n else (-e[0],e[1]),a)),self.s
    class Cancel:
        def __init__(self,s):self.C=Chart(s)
        def ispair(self,k):return False
        def valid_packet_key(self,k):return True
    rng=Random(369);checks=0
    for m,sgn in product((5,25,125),(1,-1)):
        P=PacketCoordinates(m,{'x':(Cancel(sgn),5)})
        keys=[]
        for n in (0,1):
            for a in range(-2,3):
                k=('x',(n,0,((),(a,0),(0,0))))
                k,_=P.representative(k)
                if k is not None and k not in keys:keys.append(k)
        transformed=sorted({j for k in keys for j in P.layout(k)},key=repr)
        assert len(keys)==len(transformed);checks+=1
        for _ in range(40):
            y={k:rng.randrange(m) for k in transformed}
            x=P.decode(y)
            for n in (0,1):
                raw=[]
                for a in range(-2,3):
                    key=('x',(n,0,((),(a,0),(0,0))))
                    k,s=P.representative(key);raw.append(s*x.get(k,0)%m if k else 0)
                A= P.anchor(('x',(n,0,((),(0,0),(0,0)))))
                get=lambda j:y.get(('packet',A,j),0)%m
                # Anchor uses the lexicographically smaller center; here e[1]=0.
                for j in range(3):
                    name='M'+str(j)
                    if ('packet',A,name) in y:
                        assert sum(v*q**j for v,q in zip(raw,range(-2,3)))%m==get(name)
                        checks+=1
            row={k:rng.randrange(m) for k in keys}
            assert dot(row,x,m)==dot(P.row(row),y,m);checks+=1
        with TemporaryDirectory() as d:
            # A unit/nonunit coupled row, then an independent contradictory row.
            for bad in (False,True):
                C={k:{0:5*(i+1)%m,1:5*(i+1)%m,2:(i+2)%m} for i,k in enumerate(keys)}
                C[keys[0]][0]=C[keys[0]][1]=1
                row=lambda r:{k:v.get(r,0) for k,v in C.items()}
                col=lambda *k:C[k]
                rhs={0:1,1:2 if bad else 1,2:0}
                path=Path(d)/str(bad)
                first=acquire_packets(acquire,col,row,rhs,m,m,P,max_rounds=1,checkpoint=path,identity='fixture')
                final=acquire_packets(acquire,col,row,rhs,m,m,P,max_rounds=8,checkpoint=path,identity='fixture')
                assert final['status']==('NONMEMBER' if bad else 'MEMBER');checks+=1
                if bad:assert final['mark_pair'];checks+=1
    print('PASS',checks,'packet coordinate, pairing and persistent replay checks')

def check_actual(tensor_phase=False):
    """Original centered tensor/packet integration gate, not a fixture."""
    from check_monic_fm_fibres import Mixed,shapes,diff
    from check_monic_fm_midpoint import odd_receiver
    X=Mixed(5,5,5);Y=odd_receiver(X,tensor_phase=tensor_phase,packet_persistent=True)
    C=Y.T;O=X.T;P=PacketCoordinates(X.M,{'x':(Y.S,X.G),'u':(Y.T,X.h)})
    checks=0
    for n,s,I,a in shapes(O,X.h,0):
        A=O.chart(X.h,n);e=list(A.z);e[C.C.t]=1
        if n:e[-1]=1
        key,_=P.representative(('u',(n,s,(I,tuple(e),a))))
        if key is None or C.ispair(key[1]) or not C.valid_packet_key(key[1]):continue
        for z in P.layout(key):
            col={}
            for k,v in P.column(z).items():col=axpy(col,Y.column(*k),v,X.M)
            for row,b in list(col.items())[:3]:
                assert P.row(Y.row(row)).get(z,0)%X.M==b%X.M;checks+=1
        mark=diff(O,X.h,C.include(0,{key[1]:1}))
        if not mark:continue
        out=Y.solve(mark,max_rows=12,max_rounds=8,max_nnz=20000)
        assert out['status']=='MEMBER' and out['original_witness']
        break
    else:raise AssertionError('no produced boundary')
    assert checks
    print('PASS',checks,'actual centered packet pairings and produced-boundary MEMBER')

if __name__=='__main__':
    import sys
    check()
    if '--actual' in sys.argv:check_actual('--tensor' in sys.argv)


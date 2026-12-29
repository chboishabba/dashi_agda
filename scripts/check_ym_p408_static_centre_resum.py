"""Finite static-centre orbit checks and actual small SU2 Wilson diagnostic.
Requires existing check_ym_p408_full_spatial_bidi.py (or local ym_bidi_spatial_score.py).
Not a continuum gap or certified sampling test.
"""
import importlib.util
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import numpy as np


def exact_cube():
    # Six faces of one cube: product of boundary characters is one.
    signs=[z for z in product((-1,1),repeat=6) if np.prod(z)==1]
    count=0
    for j in range(1,9):
        t=[F(((j+2*i)%9)-4,5) for i in range(6)]
        w=[np.prod([1+t[i]*z[i] for i in range(6)]) for z in signs]
        den=sum(w)/len(signs)
        for mask in range(64):
            direct=sum(v*np.prod([z[i] for i in range(6) if mask>>i&1],dtype=object) for z,v in zip(signs,w))/len(signs)
            expected=sum(np.prod([t[i] for i in range(6) if m>>i&1],dtype=object) for m in (mask,mask^63))
            assert direct==expected; count+=1
            assert direct/den==expected/(1+np.prod(t)); count+=1
        # positive fields, compare normalized excitation weight to unrestricted defects
        odds=[F(i+j,20) for i in range(6)]
        defect=sum(np.prod([odds[i] for i in range(6) if z[i]<0],dtype=object) for z in signs if min(z)<0)
        bound=np.prod([1+x for x in odds])-1
        assert 0<=defect<=bound; count+=1
        assert defect/(1+defect)<=bound/(1+bound); count+=1
    return count


def gf2_rows(L):
    sites=list(product(*(range(n) for n in L)))
    edges={(x,i):k for k,(x,i) in enumerate(product(sites,range(3)))}
    faces=[]
    def shift(x,i):return tuple((a+(j==i))%L[j] for j,a in enumerate(x))
    for i,j in ((0,1),(0,2),(1,2)):
        for x in sites:
            faces.append(sum(1<<edges[e] for e in ((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))))
    cols=[sum(((row>>e)&1)<<p for p,row in enumerate(faces)) for e in range(len(edges))]
    basis={}
    for v in cols:
        while v:
            i=v.bit_length()-1
            if i not in basis:basis[i]=v;break
            v^=basis[i]
    orbit=[0]
    for v in basis.values():orbit += [x^v for x in orbit]
    return np.array(orbit,dtype=np.uint64),np.array(faces,dtype=np.uint64),len(basis)


def actual():
    path=Path(__file__).with_name('check_ym_p408_full_spatial_bidi.py')
    if not path.exists():path=Path(__file__).with_name('ym_bidi_spatial_score.py')
    spec=importlib.util.spec_from_file_location('wilson',path);w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
    w.L=(2,2,2,8);w.coords=np.indices(w.L);w.parity=[sum(w.coords[j] for j in range(4) if j!=i)%2 for i in range(4)]
    w.rng=np.random.default_rng(369);w.beta=2.3
    orbit,faces,rank=gf2_rows(w.L[:3]);n=len(faces)
    signs=1-2*((orbit[:,None]>>np.arange(n,dtype=np.uint64))&1).astype(np.int8)
    # dual neutral masks by independent parity equations; enumerate 2^10 via row elimination
    piv={}
    for j,v0 in enumerate(faces):
        v=int(v0);mask=1<<j
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=(v,mask);break
            u,m=piv[k];v^=u;mask^=m
        if not v:
            if 'null' not in locals():null=[]
            null.append(mask)
    dual=[0]
    for v in null:dual += [x^v for x in dual]
    bits=((np.array(dual,dtype=np.uint64)[:,None]>>np.arange(n,dtype=np.uint64))&1).astype(bool)
    assert rank==14 and len(orbit)==16384 and len(dual)==1024
    assert np.all((signs[0])==1)
    def filt(f):
        # signed D/E with r=2,k=1, both arcs on T=8, same raw observable
        c=lambda r:np.mean(f*np.roll(f,-r,axis=-1),axis=-1)
        d=lambda r:c(r)-2*c(r+1)+c(r+2)
        return .04*d(2)-.8*(d(1)-2*d(2)+d(3))
    count=0;rows=[];U=w.rand((4,)+w.L)
    for _ in range(24):w.update(U,w.beta)
    for i in range(8):
        for _ in range(4):w.update(U,w.beta)
        X=np.concatenate([w.plaq(U,j,k).reshape(-1,w.L[-1]) for j,k in ((0,1),(0,2),(1,2))]);B=X.sum(axis=1)
        assert np.allclose(filt(w.beta*(1-X.mean(axis=0))),filt(-w.beta*X.mean(axis=0)));count+=1
        h=w.beta*B;ener=signs@h;mx=ener.max();weight=np.exp(ener-mx);prob=weight/weight.sum()
        # All-order surface sum at modest fields; avoid unstable signed cancellation.
        for scale in (.01,.1,.5):
            hs=scale*h;tt=np.tanh(hs);sv=np.prod(np.where(bits,tt,1),axis=1).sum()
            es=signs@hs;ref=np.exp(es-np.logaddexp(hs,-hs).sum()+n*np.log(2)).mean()
            assert np.isclose(sv,ref,rtol=1e-9,atol=1e-10);count+=1
        Fhist=-w.beta*(signs@X)/n
        vals=filt(Fhist);avg=prob@vals
        # zero temporal-frequency removal exact for every orbit configuration
        assert np.allclose(vals,filt(Fhist-Fhist.mean(axis=1,keepdims=True)),atol=1e-12);count+=len(orbit)
        best=signs[np.argmax(ener)];consistent=np.all(best*B>=0);minB=float(np.min(abs(B)))
        if consistent:
            odds=np.exp(-2*abs(h));ub=-np.expm1(-np.log1p(odds).sum());exc=weight[np.arange(len(weight))!=np.argmax(ener)].sum()/weight.sum()
            assert exc<=ub+1e-12;count+=1
            assert abs(avg-vals[np.argmax(ener)])<=2*np.max(abs(vals))*ub+1e-12;count+=1
        else:exc=float('nan');ub=float('nan')
        rows.append((i,consistent,minB,float(prob.max()),float(avg),float(vals[np.argmax(ener)]),float(exc),float(ub)))
    print('full orbit rank',rank,'patterns',len(orbit),'neutral subsets',len(dual))
    print('i coherent minabsB maxprob orbit_Q best_Q defect bound')
    for row in rows:print(*row)
    return count

if __name__=='__main__':
    print('PASS exact rational assertions:',exact_cube())
    print('PASS numerical checks:',actual())

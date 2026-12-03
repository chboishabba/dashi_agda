#!/usr/bin/env python3
"""W68: W65/W67 cutoff-centered, resumable radial residual certificate.
Actual PASS only after both inherited validated tube and exact matrix gates.
"""
import argparse, json, time
from pathlib import Path
from math import comb
from fractions import Fraction as Q
import numpy as np
import sympy as sp
import check_engineered_gravity_w67_energy_residual as w
import check_engineered_gravity_w65_variation as flow
import check_engineered_gravity_w63_fastflow as b
from check_engineered_gravity_w66_reduced_residual import angular
I,S=b.I,b.S
N,KEYS,DIMS,QN,FITQ=w.N,w.KEYS,w.DIMS,w.QN,w.FITQ
HROOT=Q('.001115')

def sources():
    root=Path(__file__).resolve().parent
    names=['check_engineered_gravity_w63_fastflow.py',
           'check_engineered_gravity_w65_variation.py',
           'check_engineered_gravity_w66_reduced_residual.py',
           'check_engineered_gravity_w67_energy_residual.py',
           Path(__file__).name]
    return {name:w.digest(root/name) for name in names}

def load(path):
    return json.loads(Path(path).read_text())

def encode(x):
    if isinstance(x,I):return {'i':w.raw(x)}
    if isinstance(x,Q):return {'q':str(x)}
    if isinstance(x,(tuple,list)):return [encode(y) for y in x]
    assert isinstance(x,int)
    return x

def decode(x):
    if isinstance(x,dict):
        if 'i' in x:return w.restore(x['i'])
        return Q(x['q'])
    if isinstance(x,list):return [decode(y) for y in x]
    return x

def tubes(mode,steps,root,batch):
    dst=root/'tubes.json'; ck=root/'tubes.partial.json'
    meta=dict(mode=mode,steps=steps,radius=str(float(HROOT)),sources=sources())
    if dst.exists():
        old=load(dst)
        assert all(old[k]==v for k,v in meta.items()) and len(old['rows'])==steps
        print('verified completed tube artifact identity',w.digest(dst),flush=True);return
    rows=[]; resume=None
    if ck.exists():
        old=load(ck);assert old['meta']==meta
        rows=old['rows'];resume=decode(old['state'])
        assert len(rows)==resume[0]
    start=time.monotonic()
    def observe(i,a,c,Y,C,ww,ec):
        assert len(rows)==i
        rows.append([w.raw(x) for x in [*Y,C,ww,ec]])
    def checkpoint(state):
        i=state[0];assert len(rows)==i
        if i%batch==0 or i==steps:
            w.save(ck,dict(meta=meta,rows=rows,state=encode(state)))
            w.progress('tubes',i-1,steps,start)
    flow.run(mode,steps,HROOT,observe=observe,require_match=False,
             resume=resume,checkpoint=checkpoint)
    assert len(rows)==steps
    w.save(dst,dict(**meta,rows=rows));print('validated tubes',w.digest(dst),flush=True)

def moment(i,j):
    a=angular(j)/Q(2*j+3)
    for k in range(1,i+1):a*=Q(2*k,2*j+2*k+3)
    return a

def exact_factor():
    K=sp.Matrix(DIMS,DIMS,lambda a,c:sp.Rational(moment(
        KEYS[a][0]+KEYS[c][0],KEYS[a][1]+KEYS[c][1])))
    L,D=K.LDLdecomposition(hermitian=False)
    assert L*D*L.T==K and all(D[i,i]>0 for i in range(DIMS))
    return w.pack([[I(Q(L[j,i])) for j in range(DIMS)] for i in range(DIMS)]),[Q(D[i,i]) for i in range(DIMS)]

def transform():
    def c(k,n):return (-1)**(n-k)*comb(n,k)*comb(n+k,k) if k<=n else 0
    return np.array([[c(i,k)*c(j,l) for k,l in KEYS] for i,j in KEYS],dtype=np.int64)

def setup(tube):
    data=load(tube);assert data['sources']==sources()
    cs,_=w.cells(tube)
    ds=max(x['delta'].bounds()[1] for x in cs)
    ls=max(x['L0'].bounds()[1] for x in cs)
    assert ds>0 and ls>0
    return cs,(ds,ls),exact_factor()

def coeffs(cell,norm):
    ds,ls=norm
    d=cell['delta']/ds;l=cell['L0']/ls
    # Signed common numerator before applying the Gram factor.
    zero=I(0);B=[[zero]*N for _ in KEYS]
    B[KEYS.index((0,0))]=[cell['eta0']*e-cell['ec2']*t/2 for e,t in zip(cell['eta'],cell['tail'])]
    B[KEYS.index((1,0))]=[cell['delta']*t/2 for t in cell['tail']]
    B[KEYS.index((0,1))]=[cell['etaV']*e for e in cell['eta']]
    scales=[d**i*l**j for i,j in KEYS]
    return w.pack(B),scales

def row_scale(A,scales):
    sl=np.array([x.lo for x in scales],dtype=object)[:,None]
    sh=np.array([x.hi for x in scales],dtype=object)[:,None]
    assert np.all(sl>=0)
    a,b=A;p=np.minimum(np.minimum(a*sl,a*sh),np.minimum(b*sl,b*sh))
    q=np.maximum(np.maximum(a*sl,a*sh),np.maximum(b*sl,b*sh))
    return p//S,-((-q)//S)

def factor(H,cell,LD):
    L,D=LD
    return row_scale(w.mm(L,H),[b.sqrt(cell['weight']*x) for x in D])

def fit(tube,root,batch):
    cs,norm,LD=setup(tube); dst=root/'fit.json';ck=root/'fit.partial.json'
    meta=dict(tubes_sha256=w.digest(tube),normalization=[str(x) for x in norm],sources=sources(),fitq=FITQ)
    if dst.exists():
        assert all(load(dst)[k]==v for k,v in meta.items())
        print('verified frozen fit identity',w.digest(dst),flush=True);return
    J=np.zeros((DIMS,DIMS));X=np.zeros((DIMS,N));start=0;T=transform()
    if ck.exists():
        old=load(ck);assert old['meta']==meta
        J=np.array(old['J']);X=np.array(old['X']);start=old['next']
    assert 0<=start<=len(cs);clock=time.monotonic()
    for i in range(start,len(cs)):
        cell=cs[i];B,scales=coeffs(cell,norm)
        A=w.pack([[scales[k] if k==j else I(0) for j in range(DIMS)] for k in range(DIMS)])
        a=w.midfloat(factor(A,cell,LD))@T
        h=w.midfloat(factor(B,cell,LD))
        J+=a.T@a;X+=a.T@h
        if (i+1)%batch==0 or i+1==len(cs):
            w.save(ck,dict(meta=meta,J=J.tolist(),X=X.tolist(),next=i+1))
            w.progress('fit',i,len(cs),clock)
    # W58's stable spectral/least-square proposal. It cannot certify anything.
    C=np.linalg.lstsq(J,X,rcond=1e-12)[0]
    assert np.all(np.isfinite(C))
    leg=np.array([[int(round(x*FITQ)) for x in row] for row in C],dtype=object)
    coeff=T.astype(object)@leg
    w.save(dst,dict(**meta,coeff=coeff.tolist(),legendre_coeff=leg.tolist()))
    print('frozen exact transformed fit',w.digest(dst),flush=True)

def matprod(A,B):
    # Exact even on the accelerated path: bound every individual partial sum.
    bound=sum(max(abs(int(x)) for x in a)*max(abs(int(x)) for x in bb) for a,bb in zip(A,B))
    if bound<2**63 and all(abs(int(x))<2**63 for x in A.flat) and all(abs(int(x))<2**63 for x in B.flat):
        return (np.asarray(A,dtype=np.int64).T@np.asarray(B,dtype=np.int64)).astype(object)
    return A.T@B

def chunk(m,r):
    G=matprod(m,m);X=matprod(abs(m),r);H=X+X.T+matprod(r,r)
    return G,H,sum(int(x)**2 for x in r.flat)

def diag_bound(H,z):
    assert np.array_equal(H,H.T) and np.all(H>=0) and all(int(x)>0 for x in z)
    return np.array([(int(x)+int(y)-1)//int(y) for x,y in zip(H@z,z)],dtype=object)

def positive(B):
    # Untrusted float inverse proposes integer congruence; only exact check pays.
    try:
        if min(B.diagonal())<=0:return None
        L=np.linalg.cholesky(np.asarray(B,dtype=float)/float(max(B.diagonal())))
        C=np.array([[int(round(x*QN)) for x in row] for row in np.linalg.inv(L.T)],dtype=object)
    except (ValueError,OverflowError,np.linalg.LinAlgError):return None
    V=C.T@B@C
    margin=min(int(V[i,i])-sum(abs(int(V[i,j])) for j in range(len(B)) if j!=i) for i in range(len(B)))
    if margin<=0:return None
    return dict(margin=margin,preconditioner=C.tolist())

def decide(G,H,err,n):
    # Exact covariance upper bound; positive weights are merely proposals.
    M5=5*n*np.eye(n,dtype=object)+np.ones((n,n),dtype=object)
    target=(4*QN//5)**2*M5
    z=np.ones(n,dtype=object)
    for attempt in range(5):
        d=diag_bound(H,z)
        proof=positive(target-5*(G+np.diag(d)))
        if proof is not None:return dict(pass_=True,route='covariance',weights=z.tolist(),diagonal=d.tolist(),**proof)
        q=H@z;scale=max(q)
        if scale==0:break
        z=np.array([max(1,int(x)*10**6//int(scale)) for x in q],dtype=object)
    # Retain the original W67 triangle/Frobenius certificate as independent bypass.
    old=w.decide(G,err,n)
    return dict(**old,route='W67-frobenius')

def certify(tube,root,batch):
    cs,norm,LD=setup(tube); fitfile=root/'fit.json'; dst=root/'certificate.json';ck=root/'certificate.partial.json'
    p=load(fitfile);meta=dict(tubes_sha256=w.digest(tube),fit_sha256=w.digest(fitfile),sources=sources(),scale=QN)
    assert p['tubes_sha256']==meta['tubes_sha256'] and p['sources']==meta['sources']
    assert p['normalization']==[str(x) for x in norm] and p['fitq']==FITQ
    assert len(p['coeff'])==DIMS and all(len(row)==N for row in p['coeff'])
    C=w.pack([[I(Q(x,FITQ)) for x in row] for row in p['coeff']])
    G=np.zeros((N,N),dtype=object);H=G.copy();err=0;start=0
    if ck.exists():
        old=load(ck);assert old['meta']==meta
        G=np.array(old['G'],dtype=object);H=np.array(old['H'],dtype=object);err=old['err'];start=old['next']
    assert 0<=start<=len(cs);clock=time.monotonic()
    mids=[];rads=[]
    for i in range(start,len(cs)):
        cell=cs[i];B,scales=coeffs(cell,norm)
        R=factor(w.sub(B,row_scale(C,scales)),cell,LD)
        m,r=w.quant(*R);mids.extend(m);rads.extend(r)
        if (i+1)%batch==0 or i+1==len(cs):
            g,h,e=chunk(np.asarray(mids,dtype=object),np.asarray(rads,dtype=object))
            G+=g;H+=h;err+=e;mids=[];rads=[]
            w.save(ck,dict(meta=meta,G=G.tolist(),H=H.tolist(),err=err,next=i+1))
            w.progress('certify',i,len(cs),clock)
    assert np.array_equal(G,G.T) and np.array_equal(H,H.T)
    result=decide(G,H,err,N)
    w.save(dst,dict(**result,**meta,G=G.tolist(),H=H.tolist(),err=err))
    print('PASS' if result['pass_'] else 'UNKNOWN',result['route'],flush=True)
    return result['pass_']

def selftest():
    from itertools import product
    for i,j in product(range(9),repeat=2):
        assert moment(i,j)==angular(j)*sum(Q((-1)**k*comb(i,k),2*(j+k)+3) for k in range(i+1))
    exact_factor()
    x=sp.symbols('x')
    for n in range(5):
        assert sp.expand(sum((-1)**(n-k)*comb(n,k)*comb(n+k,k)*x**k for k in range(n+1))-sp.legendre(n,2*x-1))==0
    M=np.array([[3,-2],[1,4],[-3,1]],dtype=object);E=np.array([[1,2],[2,0],[1,1]],dtype=object)
    G,H,err=chunk(M,E);d=diag_bound(H,np.array([2,3],dtype=object))
    upper=sp.Matrix((G+np.diag(d)).tolist())
    for s in product((-1,0,1),repeat=6):
        F=M+E*np.array(s,dtype=object).reshape(3,2)
        B=upper-sp.Matrix((F.T@F).tolist())
        assert B[0,0]>=0 and B[1,1]>=0 and B.det()>=0
    assert decide(G,H,err,2)['pass_']
    assert not decide(np.eye(2,dtype=object)*QN**2*10,np.zeros((2,2),dtype=object),0,2)['pass_']
    print('PASS exact beta/Gram/Legendre/uncertainty controls',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('phase',choices=['selftest','tubes','fit','certify'])
    p.add_argument('--mode',type=int,choices=[3,4],default=3);p.add_argument('--steps',type=int,default=2400)
    p.add_argument('--batch',type=int,default=100);p.add_argument('--work',required=True)
    a=p.parse_args();assert a.batch>0 and a.steps>0
    root=Path(a.work);root.mkdir(parents=True,exist_ok=True)
    if a.phase=='selftest':selftest()
    elif a.phase=='tubes':tubes(a.mode,a.steps,root,a.batch)
    else:
        tube=root/'tubes.json';data=load(tube);assert data['mode']==a.mode and data['steps']==a.steps
        if a.phase=='fit':fit(tube,root,a.batch)
        else:raise SystemExit(0 if certify(tube,root,a.batch) else 2)

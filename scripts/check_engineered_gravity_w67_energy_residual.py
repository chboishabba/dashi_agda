#!/usr/bin/env python3
"""Whole-cell factor certificate, conditional on W65/W66. No sampled spectrum."""
import argparse, hashlib, json, time
from pathlib import Path
from math import isqrt
from fractions import Fraction as Q
import numpy as np
import sympy as sp
import check_engineered_gravity_w63_fastflow as b
import check_engineered_gravity_w65_variation as flow
from check_engineered_gravity_w66_reduced_residual import angular
I,S=b.I,b.S
N=128; ORDER=4; QN=10**8; FITQ=10**12
KEYS=[(i,j) for i in range(ORDER+1) for j in range(ORDER+1)]
DIMS=len(KEYS)

def save(path,data):
    p=Path(path); t=p.with_suffix(p.suffix+'.tmp')
    t.write_text(json.dumps(data,separators=(',',':'))); t.replace(p)
def digest(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def raw(x):return [x.lo,x.hi]
def restore(x):return I.raw(*x)
def progress(phase,i,n,start):
    if (i+1)%100==0 or i+1==n:
        elapsed=max(time.monotonic()-start,.001)
        print(phase,i+1,'/',n,'rate',(i+1)/elapsed,'ETA',elapsed*(n-i-1)/(i+1),flush=True)

def tubes(mode,steps,path):
    rows=[]; start=time.monotonic()
    def observe(i,a,c,Y,C,w,ec):
        rows.append([raw(x) for x in [*Y,C,w,ec]])
        progress('tubes',i,steps,start)
    # Root membership is inherited from W65; not a new matching assertion.
    flow.run(mode,steps,Q('.001115'),observe=observe,require_match=False)
    assert len(rows)==steps
    save(path,dict(mode=mode,steps=steps,radius='0.001115',rows=rows))
    print('complete tube export',digest(path),flush=True)

def ramp_primitive(r,j):
    return (max(N*r-j,Q(0))**2-max(N*r-j-1,Q(0))**2)/Q(2*N)
def ramp_eta(r,j):
    if r==0:return Q(N if j==0 else 0)
    return min(Q(1),max(Q(0),N*r-j))/r
def ramp_box(a,c,j):
    points=[a,c]+[x for x in (Q(j,N),Q(j+1,N)) if a<x<c]
    vals=[ramp_eta(x,j) for x in points]
    return I(min(vals),max(vals))

def cells(path):
    data=json.loads(Path(path).read_text()); n=data['steps']
    assert n>0 and data['mode'] in (3,4) and data['radius']=='0.001115' and len(data['rows'])==n
    out=[]
    for i,row in enumerate(data['rows']):
        a,c=Q(i,n),Q(i+1,n); r=I(a,c)
        X=[restore(x) for x in row[:4]]
        C,w,ec=map(restore,row[4:]); q,nu,u,z=[x*s for x,s in zip(X,flow.scales)]
        F=1-2*r*r*u; NN=b.ex(nu); N2=NN**2; A=NN*b.sqrt(F); v=z/A
        m,mq=b.mass(q,w); E0=N2*m*m; delta=b.pos(ec*ec-E0)
        t=b.pos((ec/(NN*m))**2-1); th=t.bounds()[1]
        assert th<=Q('.05') and F.bounds()[0]>Q('.999') and C.lo>0 and m.lo>0
        P=m*b.sqrt(t); L0=r*r*delta/N2
        rho,pr,Sq=b.matter(q,nu,C,w,ec); V,Vq=b.potential(q); rho=b.pos(rho)
        J=Sq*I(1-th/(3*(1+th)),1)
        A2=rho/4*I(1-2*th/(3*(1+th)),1)
        K=r*r*(2*u+(pr-rho)/2-V)
        d=(J+2*A2*r*r*v)/F-2*((Vq+Sq)/F-v-K*v/F)
        weight=b.pos(2*b.pi*C*r*r*P**3/(b.sqrt(F)*E0)*(c-a))
        out.append(dict(a=a,c=c,E0=E0,delta=delta,L0=L0,ec2=ec*ec,
                        d=d,weight=weight,eta0=N2*(m*mq+r*r*v*m*m/2),
                        etaV=N2*v*L0/2))
    tail=[I(0)]*N
    for cell in reversed(out):
        a,c=cell['a'],cell['c']; d=cell['d']
        areas=[ramp_primitive(c,j)-ramp_primitive(a,j) for j in range(N)]
        assert all(x>=0 for x in areas)
        cell['tail']=[v+d*I(0,w) for v,w in zip(tail,areas)]
        cell['eta']=[ramp_box(a,c,j) for j in range(N)]
        tail=[v+d*w for v,w in zip(tail,areas)]
    elo=min(x['E0'].bounds()[0] for x in out)
    ehi=max(x['ec2'].bounds()[1] for x in out)
    lhi=max(x['L0'].bounds()[1] for x in out)
    assert elo<ehi and lhi>0
    return out,((elo+ehi)/2,(ehi-elo)/2,lhi/2,lhi/2)

def pack(rows):
    return tuple(np.array([[getattr(x,key) for x in row] for row in rows],dtype=object)
                 for key in ('lo','hi'))
def midrad(A):
    l,h=A; m=(l+h)//2; return m,np.maximum(m-l,h-m)
def mm(A,B):
    a,ar=midrad(A); c,cr=midrad(B)
    p=a@c; e=abs(a)@cr+ar@abs(c)+ar@cr
    return (p-e)//S,-((-(p+e))//S)
def add(A,B):return A[0]+B[0],A[1]+B[1]
def sub(A,B):return A[0]-B[1],A[1]-B[0]
def midfloat(A):return np.asarray(A[0]+A[1],dtype=float)/(2*S)

def legendre_affine(a,c):
    polys=[[I(1)]+[I(0)]*ORDER,[a,c]+[I(0)]*(ORDER-1)]
    for j in range(1,ORDER):
        p=polys[-1]; prev=polys[-2]
        polys.append([((2*j+1)*(a*p[i]+(c*p[i-1] if i else I(0)))-j*prev[i])/(j+1)
                      for i in range(ORDER+1)])
    return polys

def exact_factor():
    K=sp.Matrix(DIMS,DIMS,lambda a,c:sp.Rational(
        angular(KEYS[a][1]+KEYS[c][1])/Q(2*sum(KEYS[a]+KEYS[c])+3)))
    L,D=K.LDLdecomposition(hermitian=False)
    assert L*D*L.T==K and all(D[i,i]>0 for i in range(DIMS))
    return [[Q(L[j,i]) for j in range(DIMS)] for i in range(DIMS)],[Q(D[i,i]) for i in range(DIMS)]

def factors(cell,norm,LD):
    e,es,l,ls=norm; E0,delta,L0=cell['E0'],cell['delta'],cell['L0']
    ep=legendre_affine((E0-e)/es,delta/es)
    lp=legendre_affine(I(-l/ls),L0/ls)
    local=pack([[ep[k][i]*lp[m][j] for k,m in KEYS] for i,j in KEYS])
    L,D=LD
    W=[[b.sqrt(cell['weight']*D[i])*L[i][j] for j in range(DIMS)] for i in range(DIMS)]
    A=mm(pack(W),local)
    i0,iU,iV=KEYS.index((0,0)),KEYS.index((1,0)),KEYS.index((0,1))
    E=pack([[row[i0]*cell['eta0']+row[iV]*cell['etaV']] for row in W])
    T=pack([[-(row[i0]*E0+row[iU]*delta)/2] for row in W])
    B=add(mm(E,pack([cell['eta']])),mm(T,pack([cell['tail']])))
    return A,B

def fit(path,out):
    cs,norm=cells(path); LD=exact_factor(); J=np.zeros((DIMS,DIMS)); X=np.zeros((DIMS,N))
    start=time.monotonic()
    for i,cell in enumerate(cs):
        A,B=map(midfloat,factors(cell,norm,LD))
        J+=A.T@A; X+=A.T@B
        progress('fit',i,len(cs),start)
    coeff=np.linalg.lstsq(J,X,rcond=1e-12)[0]  # proposal only
    assert np.all(np.isfinite(coeff))
    frozen=[[int(round(v*FITQ)) for v in row] for row in coeff]
    save(out,dict(tubes_sha256=digest(path),fitq=FITQ,coeff=frozen,
                  normalization=[str(x) for x in norm]))
    print('frozen fit',digest(out),flush=True)

def quant(lo,hi):
    m=(lo+hi)*QN//(2*S)
    r=np.maximum(abs(lo*QN-m*S),abs(hi*QN-m*S))
    return m,(r+S-1)//S

def gram_integer(rows):
    bound=sum(max(abs(int(x)) for x in row)**2 for row in rows)
    if bound<2**63:
        a=np.asarray(rows,dtype=np.int64)
        return (a.T@a).astype(object)
    a=np.asarray(rows,dtype=object); return a.T@a

def decide(G,err,n):
    e2=(err+n-1)//n; e=isqrt(e2); e+=e*e<e2
    budget=4*QN//5-e
    if budget<=0:return dict(pass_=False,epsilon_num=e,reason='error budget exhausted')
    B=budget*budget*(5*n*np.eye(n,dtype=object)+np.ones((n,n),dtype=object))-5*G
    try:
        if max(B.diagonal())<=0:raise np.linalg.LinAlgError('nonpositive diagonal')
        L=np.linalg.cholesky(np.asarray(B,dtype=float)/float(max(B.diagonal())))
        C=np.array([[int(round(x*QN)) for x in row] for row in np.linalg.inv(L.T)],dtype=object)
    except (np.linalg.LinAlgError,ValueError,OverflowError):
        return dict(pass_=False,epsilon_num=e,budget_num=budget,reason='proposal failed; inconclusive')
    H=C.T@B@C
    margin=min(int(H[i,i])-sum(abs(int(H[i,j])) for j in range(n) if j!=i) for i in range(n))
    # H>0 implies C invertible and therefore B>0.
    return dict(pass_=margin>0,epsilon_num=e,budget_num=budget,margin=margin,
                preconditioner=C.tolist(),gram_integer=G.tolist(),error_square_integer=err)

def certify(path,fitpath,out):
    cs,norm=cells(path); LD=exact_factor(); proposal=json.loads(Path(fitpath).read_text())
    assert proposal['tubes_sha256']==digest(path) and proposal['fitq']==FITQ
    assert proposal['normalization']==[str(x) for x in norm]
    assert len(proposal['coeff'])==DIMS and all(len(r)==N for r in proposal['coeff'])
    C=pack([[I(Q(x,FITQ)) for x in row] for row in proposal['coeff']])
    G=np.zeros((N,N),dtype=object); err=0; pending=[]; start=time.monotonic()
    for i,cell in enumerate(cs):
        A,B=factors(cell,norm,LD); lo,hi=sub(B,mm(A,C))
        m,r=quant(lo,hi); err+=sum(int(x)**2 for x in r.flat); pending.extend(m)
        if len(pending)>=1000 or i+1==len(cs):
            G+=gram_integer(pending); pending=[]
        progress('certify',i,len(cs),start)
    result=decide(G,err,N)
    save(out,dict(**result,tubes_sha256=digest(path),fit_sha256=digest(fitpath),scale=QN))
    print('epsilon upper',result['epsilon_num']/QN,'PASS' if result['pass_'] else 'UNKNOWN',flush=True)
    return result['pass_']

def selftest():
    lo=np.array([[-S//3,S//7],[0,-S//8]],dtype=object); hi=lo+10**24
    m,r=quant(lo,hi)
    assert np.all(m*S-r*S<=lo*QN) and np.all(m*S+r*S>=hi*QN)
    assert decide(m.T@m,sum(int(x)**2 for x in r.flat),2)['pass_']
    assert not decide(np.array([[4*QN**2,0],[0,0]],dtype=object),0,2)['pass_']
    assert not decide(np.zeros((2,2),dtype=object),2*QN**2,2)['pass_']
    assert ramp_box(Q(0),Q(1,N),0).bounds()==(Q(N),Q(N))
    assert ramp_primitive(Q(1),0)==1-Q(1,2*N)
    exact_factor()
    assert all(isinstance(ramp_primitive(Q(i,N),j),Q) for i in range(N+1) for j in range(N))
    assert all(sum(ramp_primitive(Q(i+1,2400),j)-ramp_primitive(Q(i,2400),j) for i in range(2400))==ramp_primitive(Q(1),j) for j in (0,1,N-1))
    assert np.array_equal(gram_integer(m),m.T@m)
    print('PASS synthetic exact controls; no physical matrix certified',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('phase',choices=['selftest','tubes','fit','certify'])
    p.add_argument('--mode',type=int,choices=[3,4],default=3); p.add_argument('--steps',type=int,default=2400)
    p.add_argument('--work',default='w67-mode3'); args=p.parse_args()
    root=Path(args.work); root.mkdir(parents=True,exist_ok=True)
    t,f,o=[root/x for x in ('tubes.json','fit.json','certificate.json')]
    if args.phase=='selftest':selftest()
    elif args.phase=='tubes':tubes(args.mode,args.steps,t)
    elif args.phase=='fit':fit(t,f)
    else:raise SystemExit(0 if certify(t,f,o) else 2)

#!/usr/bin/env python3
"""Two-step literal rooted implicit SU2 constrained stationary coefficient.
Sparse finite periodic diagnostics, not a directed infinite-volume enclosure.
"""
import itertools as it
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, bmat
from scipy.sparse.linalg import splu, spsolve

OFF=list(it.product(range(2),repeat=4))

def sites(shape):return list(it.product(*(range(n) for n in shape)))
def shift(x,i,n=1):return tuple(a+(n if k==i else 0) for k,a in enumerate(x))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
class Lattice:
    def __init__(self,shape,phase=(1,1,1,1)):
        self.shape=shape;self.phase=phase; self.edges=[(x,i) for x in sites(shape) for i in range(4)]
        self.ids={e:k for k,e in enumerate(self.edges)}
        self.free=np.array([k for k,(x,i) in enumerate(self.edges) if not(x[i]%2==0 and all(x[j]%2==0 for j in range(i+1,4)))])
        self.n=len(self.free);self.remap=np.full(len(self.edges),-1);self.remap[self.free]=np.arange(self.n)
        self.coarse=tuple(n//2 for n in shape)
    def edge(self,x,i,s=1):
        k=self.remap[self.ids[(tuple(a%n for a,n in zip(x,self.shape)),i)]]
        phase=int(np.prod([p**(a//n) for a,n,p in zip(x,self.shape,self.phase)]))
        return k,s,phase
    def conn(self,x,r):
        seq=[]
        for j in range(4):
            if r[j]:seq.append(self.edge(x,j));x=shift(x,j)
        return seq
    def paths(self):
        for b in sites(self.coarse):
            x=tuple(2*a for a in b)
            for i in range(4):
                yield [self.conn(x,r)+[self.edge(add(x,r),i),self.edge(shift(add(x,r),i),i)]+[(k,-s,p) for k,s,p in reversed(self.conn(shift(x,i,2),r))] for r in OFF]
    def faces(self):
        for x in sites(self.shape):
            for i in range(4):
                for j in range(i+1,4):yield [self.edge(x,i),self.edge(shift(x,i),j),self.edge(shift(x,j),i,-1),self.edge(x,j,-1)]

def outer(a,b):return np.outer(a,b)
def sym(a,b):return (outer(a,b)+outer(b,a))/2

def path_jet(path, ids, u):
    """Cartan base A; transverse linear Z+it b+t² d; Cartan quadratic z* (C+t E) z."""
    n=len(ids); A=0.; Z=np.zeros(n); b=Z.copy(); d=Z.copy(); C=np.zeros((n,n),complex); E=np.zeros((n,n))
    for k,s,phase in path:
        if k<0:continue
        z=np.zeros(n);z[ids[k]]=s*phase; a=s*u[k]
        h=A*z-a*Z
        # BCH with [x,y]=2 cross; signed path order is preserved.
        d+=a*b-(A-a)*h/3
        E+=-sym(b,z)+sym(Z-z,h)/3
        C+=(outer(Z,z)-outer(z,Z))/(2j)
        b+=h;Z+=z;A+=a
    return A,Z,b,d,C,E

def local(paths,u,mean):
    keys=sorted({k for p in paths for k,s,phase in p if k>=0});ids={k:i for i,k in enumerate(keys)}
    terms=[path_jet(p,ids,u) for p in paths]; A,Z,b,d,C,E=[sum(t[i] for t in terms)/len(terms) for i in range(6)]
    if mean:
        for a,z,*_ in terms:
            h=a*Z-A*z
            d+=a*h/(3*len(terms)); E-=sym(z,h)/(3*len(terms))
    return np.array(keys),A,Z,b,d,C,E

def assemble(rows,cols,vals,shape):
    if not vals:return csr_matrix(shape)
    out=coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=shape).tocsr();out.eliminate_zeros();return out

def derivative_rows(paths,n,u,lam=None):
    paths=list(paths); rows=[];cols=[];j=[[],[],[]]; rr=[];cc=[]; hh=[[],[]]
    for i,p in enumerate(paths):
        k,A,Z,b,d,C,E=local(p,u,True);rows.append(np.full(len(k),i));cols.append(k)
        for out,v in zip(j,[Z,1j*b,d]):out.append(v)
        if lam is not None and lam[i]!=0:
            rr.append(np.repeat(k,len(k)));cc.append(np.tile(k,len(k)))
            hh[0].append((2*lam[i]*C).ravel());hh[1].append((2*lam[i]*E).ravel())
    return [assemble(rows,cols,v,(len(paths),n)) for v in j],[assemble(rr,cc,v,(n,n)) for v in hh]

def action(lattice,u):
    rr=[];cc=[];v=[[],[],[],[]]
    for p in lattice.faces():
        k,A,Z,b,d,C,E=local([p],u,False)
        # Complete original Wilson action, including the direct fourth-power trace.
        h0=outer(Z,Z)
        h1=1j*(outer(Z,b)-outer(b,Z))+2*A*C
        h2=outer(Z,d)+outer(d,Z)+outer(b,b)+2*A*E-A*A*h0/6
        par=-A*A*h0/2
        rr.append(np.repeat(k,len(k)));cc.append(np.tile(k,len(k)))
        for out,x in zip(v,[h0,h1,h2,par]):out.append(x.ravel())
    return [assemble(rr,cc,x,(lattice.n,lattice.n)) for x in v]

def logabs(m):
    f=splu(m.tocsc(),permc_spec='COLAMD');return float(np.log(np.abs(f.U.diagonal())).sum())

def border(H,Q):return bmat([[H,Q.conj().T],[Q,None]],format='csc')
def nested(H,J,Q,R):
    # Variables x,y,lambda1,lambda2; J=F1', Q=F2', R=retained embedding.
    return bmat([[H,None,J.conj().T,None],[None,Q[0],-R.T,Q[1].conj().T],[J,-R,None,None],[None,Q[1],None,None]],format='csc')

def setup(shape,axis,mode):
    fine=Lattice(shape);mid=Lattice(fine.coarse);n=fine.n;m=mid.n
    P=csr_matrix((np.ones(m),(mid.free,np.arange(m))),shape=(len(mid.edges),m))
    Q1=derivative_rows(fine.paths(),n,np.zeros(n))[0][0].real
    Q2=derivative_rows(mid.paths(),m,np.zeros(m))[0][0].real
    H=action(fine,np.zeros(n))[0].real
    q=np.array([((-1.)**b[0] if mode else 1.) if i==axis else 0. for b in sites(mid.coarse) for i in range(4)])
    M=nested(H,Q1,(csr_matrix((m,m)),Q2),P)
    rhs=np.r_[np.zeros(n+m+Q1.shape[0]),q];sol=spsolve(M,rhs)
    assert np.max(abs(M@sol-rhs))<1e-8
    u,y=sol[:n],sol[n:n+m];l1=-sol[n+m:n+m+Q1.shape[0]];l2=-sol[-len(q):]
    assert np.max(abs(Q1@u-P@y))<1e-8 and np.max(abs(Q2@y-q))<1e-8
    energy=float(u@H@u);haar=2*(float(y@y)-float(q@q))/3
    print('shape',shape,'axis/mode',axis,mode,'fine/mid',n,m,'tree energy',energy,flush=True)
    return P,u,y,l1,l2,q,energy,haar

def calc(shape,phase,base,check=False):
    fine=Lattice(shape,phase);mid=Lattice(fine.coarse,phase);n=fine.n;m=mid.n
    P,u,y,l1,l2,q,energy,haar=base
    j1,r1=derivative_rows(fine.paths(),n,u,l1);j2,r2=derivative_rows(mid.paths(),m,y,l2)
    h0,h1,h2,hp=action(fine,u);h1=h1-r1[0];h2=h2-r1[1]
    Z=csr_matrix((m,m));E=np.vstack([np.zeros((n,m)),P.toarray()]);
    def trace(H,J,Q,R):
        mats=[border(h,j) for h,j in zip(H,J)]
        fac=splu(mats[0].tocsc()); G0=fac.solve(E.astype(mats[0].dtype));G1=-fac.solve(mats[1]@G0);G2=-fac.solve(mats[1]@G1+mats[2]@G0)
        for i,g in enumerate([G0,G1,G2]):
            err=mats[0]@g + (mats[1]@G0 if i==1 else (mats[1]@G1+mats[2]@G0 if i==2 else -E))
            assert np.max(abs(err))<1e-7
        S=[-E.T@g-r.toarray() for g,r in zip([G0,G1,G2],R)]
        O=[border(csr_matrix(s),q).toarray() for s,q in zip(S,Q)]
        for a in O:assert np.max(abs(a-a.conj().T))<1e-8
        a=np.linalg.solve(O[0],O[1]);b=np.linalg.solve(O[0],O[2]);res=float(np.trace(2*b-a@a).real)
        if check:
            t=.01
            Hi=H[0]+t*H[1]+t*t*H[2];Ji=J[0]+t*J[1]+t*t*J[2];Qi=Q[0]+t*Q[1]+t*t*Q[2];Ri=-R[0]-t*R[1]-t*t*R[2]
            direct=logabs(nested(Hi,Ji,(Ri,Qi),P))-logabs(border(Hi,Ji))
            full=splu(border(Hi,Ji));Sch=-E.T@full.solve(E.astype(Hi.dtype))+Ri.toarray()
            _,ld=np.linalg.slogdet(border(csr_matrix(Sch),Qi).toarray());assert abs(direct-ld)<1e-7,(direct,ld)
            baseval=np.linalg.slogdet(O[0])[1]
            assert abs(2*(ld-baseval)/t**2-res)<.1,(res,2*(ld-baseval)/t**2)
        return res,float(np.linalg.slogdet(O[0])[1])
    # J0 may be real; use complex dtype for transverse factorization.
    tr=trace([h0.astype(complex),h1,h2],j1,j2,[Z,*r2])
    par=trace([h0,csr_matrix((n,n)),hp],[j1[0].real,csr_matrix(j1[0].shape),csr_matrix(j1[0].shape)],[j2[0].real,csr_matrix(j2[0].shape),csr_matrix(j2[0].shape)],[Z,Z,Z])
    return tr[0]+par[0]/2+haar,tr[0],par[0]/2,haar,tr[1]+par[1]/2

def run(shape,axis=1,mode=1,full=False):
    base=setup(shape,axis,mode);vals=[]
    for phase in (list((1,*p) for p in it.product((1,-1),repeat=3)) if full else [(1,1,1,1)]):
        value=calc(shape,phase,base,check=not vals);vals.append(value);print('phase',phase,'adjacent',value,flush=True)
    total=np.sum(vals,axis=0);vol=np.prod(tuple(n//4 for n in shape))*len(vals)
    print('SUM',total,'per terminal cell',total/vol,'tree ratio',total[0]/(base[-2]*len(vals)) if abs(base[-2])>1e-9 else 'flat',flush=True)
    if full:
        short=np.sum([v for phase,v in zip(( (1,*p) for p in it.product((1,-1),repeat=3)),vals) if phase[-1]==1],axis=0)
        winding=2*short-total
        print('short',short,'even minus odd',winding,flush=True)
    return total

def check_local():
    # Independent quaternion power series, not the complex recurrence above.
    def mul(a,b):
        c=np.zeros((4,4))
        for i in range(4):
            for j in range(4-i):
                x,y=a[i],b[j];c[i+j,0]+=x[0]*y[0]-x[1:]@y[1:]
                c[i+j,1:]+=x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:],y[1:])
        return c
    def exp(a,b=None,c=None):
        b=np.zeros(3) if b is None else b;c=np.zeros(3) if c is None else c
        p=np.zeros((4,4));p[0,0]=1;p[1,1:]=a;p[2,0]=-a@a/2;p[2,1:]=b;p[3,0]=-a@b;p[3,1:]=c-(a@a)*a/6;return p
    def log(p):
        a,b,c=p[1:,1:];return np.array([a,b,c+(a@a)*a/6])
    def logs(paths,u,w,e):
        x=np.column_stack([e*w.real,e*w.imag,u]);out=[]
        for path in paths:
            p=exp(np.zeros(3))
            for k,s,ph in path:
                if k>=0:
                    a=x[k].copy();a[:2]*=ph;p=mul(p,exp(s*a))
            out.append(log(p))
        return np.array(out)
    def mean(paths,u,w,e):
        h=logs(paths,u,w,e);a,b,c=h.mean(axis=0)
        c=c-np.mean([np.cross(x,np.cross(x,a)) for x in h[:,0]],axis=0)/3
        m=np.array([a,b,c]);res=np.mean([log(mul(exp(*x),exp(*(-m)))) for x in h],axis=0)
        assert np.max(abs(res))<2e-10
        return m
    def cplx(v):return v[0]+1j*v[1]
    rng=np.random.default_rng(91);checks=0
    for _ in range(16):
        u=rng.integers(-2,3,6).astype(float);w=rng.integers(-2,3,6)+1j*rng.integers(-2,3,6)
        paths=[[(int(k),int(s),int(ph)) for k,s,ph in zip(rng.integers(0,6,6),rng.choice((-1,1),6),rng.choice((-1,1),6))] for __ in range(4)]
        k,A,Z,b,d,C,E=local(paths,u,True);z=w[k]
        p=mean(paths,u,w,1);p2=mean(paths,u,w,2)
        for a,b0 in [(p[0,2],A),(cplx(p[0]),Z@z),(cplx(p[1]),1j*b@z),(p[1,2],(z.conj()@C@z).real),((8*cplx(p[2])-cplx(p2[2]))/6,d@z),(p[2,2],z.conj()@E@z)]:
            assert abs(a-b0)<2e-9,(a,b0);checks+=1
        # Independently extract quadratic perturbation from original Wilson
        # quartic trace of one literal plaquette-type word.
        path=paths[:1];k,A,Z,b,d,C,E=local(path,u,False);z=w[k]
        h0=outer(Z,Z);h1=1j*(outer(Z,b)-outer(b,Z))+2*A*C
        h2=outer(Z,d)+outer(d,Z)+outer(b,b)+2*A*E-A*A*h0/6
        def action_poly(e):
            a,b,c=logs(path,u,w,e)[0];return np.array([a@a/2,a@b,a@c+b@b/2-(a@a)**2/24])
        f0=action_poly(0);f1=(action_poly(1)+action_poly(-1))/2;f2=(action_poly(2)+action_poly(-2))/2
        got=(16*(f1-f0)-(f2-f0))/12
        for a,b0 in zip(got,[(z.conj()@h@z).real/2 for h in (h0,h1,h2)]):
            assert abs(a-b0)<2e-8,(a,b0);checks+=1
    print('PASS',checks,'independent quaternion implicit and Wilson trace jet controls',flush=True)


def check_schur():
    import sympy as s
    rng=np.random.default_rng(93);checks=0
    for _ in range(8):
        def mat(n,m):return s.Matrix(rng.integers(-2,3,(n,m)).tolist())
        a=mat(3,3);a=a.T*a+s.eye(3);b=mat(3,3);b=b+b.T;c=mat(3,3);c=c+c.T
        e=mat(3,2);h=mat(2,2);h=h.T*h+e.T*a.inv()*e+s.eye(2)
        h1=mat(2,2);h1=h1+h1.T;h2=mat(2,2);h2=h2+h2.T
        g0=a.inv()*e;g1=-a.inv()*b*g0;g2=-a.inv()*(b*g1+c*g0)
        o0=h-e.T*g0;o1=h1-e.T*g1;o2=h2-e.T*g2
        M0=a.row_join(e).col_join(e.T.row_join(h));M1=s.diag(b,h1);M2=s.diag(c,h2)
        def dd(x,y,z):return s.trace(2*x.inv()*z-(x.inv()*y)**2)
        assert dd(M0,M1,M2)-dd(a,b,c)==dd(o0,o1,o2);checks+=1
        t=s.Rational(1,11);M=M0+t*M1+t*t*M2;A=a+t*b+t*t*c;O=h+t*h1+t*t*h2-e.T*A.inv()*e
        assert M.det()==A.det()*O.det();checks+=1
    print('PASS',checks,'exact adjacent Schur determinant/jet identities',flush=True)

if __name__=='__main__':
    import sys
    if 'test' in sys.argv:check_local();check_schur();sys.exit()
    shape=tuple(map(int,sys.argv[1].split(','))) if len(sys.argv)>1 else (8,4,4,4)
    run(shape,axis=int(sys.argv[2]) if len(sys.argv)>2 else 1,mode=int(sys.argv[3]) if len(sys.argv)>3 else 1,full='full' in sys.argv)

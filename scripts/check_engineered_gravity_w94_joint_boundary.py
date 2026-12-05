"""W94 joint original frozen F8 wall/constraint inverse. Numerical diagnostics only."""
import argparse,json,hashlib
from pathlib import Path
import numpy as np
from scipy.linalg import qr,expm,svd
import check_engineered_gravity_w93_f8_normal as w93
owner=w93.owner

class Joint(w93.Collar):
    def __init__(self,t,k,n,coeff,outer):
        super().__init__(t,k,n,coeff);self.outer=outer
        self.gauss_nodes=[]
        for x in (np.arange(n)+.5)*self.dx:
            pair=[]
            for v in (-1,1):
                y=x+v*self.dx/(2*np.sqrt(3));a,c,N,Nn,Nt=owner.geo(t,y);Bt,_,_,B3,V=coeff(t,y)
                pair.append((a,c,N,Nn,Nt,Bt,B3,V))
            self.gauss_nodes.append(pair)
    def frame(self,z):
        N=owner.geo(self.t,self.d)[2];I=w93.I;Z=w93.Z
        Q=qr(np.vstack([I,-z/(N*self.scale)*I]) if self.outer=='incoming' else np.vstack([Z,I]),mode='economic')[0]
        # Fourth-order two-node Magnus rule, reversed normal direction.
        for pair in reversed(self.gauss_nodes):
            A,B=[self.normal(z,r) for r in pair];h=-self.dx
            O=h*(A+B)/2+np.sqrt(3)*h*h/12*(A@B-B@A)
            Q=qr(expm(O)@Q,mode='economic')[0]
        return Q
    def joint(self,z):
        Q=self.frame(z);A=self.wall(z,Q);B=A[:15,:15];C=A[:15,15:];X=np.linalg.solve(B,C);s=self.scale;t=self.t;k=self.k
        # Independent constraint rows evaluated on ALL metric/material columns.
        G=np.zeros((5,19),complex);J=np.zeros((1,19),complex);W=np.zeros((10,19),complex)
        for i in range(19):
            y=Q[:,i] if i<15 else np.zeros(30,complex);m=np.eye(4,dtype=complex)[:,i-15] if i>=15 else np.zeros(4,complex)
            p=owner.unpack(y[:15]);pn=owner.unpack(s*y[15:]);_,_,T,skew=owner.boundary(t,k,p,z*p,m,z*m,np.zeros((4,4)),np.zeros(4))
            G[:,i]=owner.divtrace(t,k,0,p,z*p,pn)/s
            J[0,i]=gauss(t,k,z,p,T)/s**2
            W[:,i]=np.array([skew[a,b] for a in range(5) for b in range(a+1,5)])/s
        F=np.vstack([A[15:],G,J,W]);D=F[:,:15];E=F[:,15:];H=E-D@X
        # Exact elimination: input (x,m)=(a-Xm,m), output subtract D B^-1 top rows.
        # Use triangular factors to derive a lower bound for the *sampled matrix*.
        Bi=np.linalg.solve(B,np.eye(15));res=np.linalg.norm(np.eye(15)-B@Bi,2)
        assert res<1
        beta=np.linalg.norm(Bi,2)/(1-res);Tn=1+np.linalg.norm(X,2);Ln=1+np.linalg.norm(D@Bi,2)
        singular=svd(H,compute_uv=False);joint=np.vstack([A,G,J,W]);sigma=svd(joint,compute_uv=False)[-1]
        bound=min(1/beta,singular[-1])/(Tn*Ln)
        assert bound<=sigma*(1+1e-10)
        # The least-squares material inverse needs the RHS compatibility residual.
        P=H@np.linalg.pinv(H);assert np.linalg.norm(P@P-P)<1e-8
        _,_,vh=svd(A);v=vh[-1].conj();v/=np.linalg.norm(v)
        return dict(z=[z.real,z.imag],reduced_sigma=float(svd(A,compute_uv=False)[-1]),joint_sigma=float(sigma),schur_joint_sigma=float(singular[-1]),sampled_lower=float(bound),harmonic_schur_sigma=float(svd(H[:9],compute_uv=False)[-1]),inverse_residual=float(res),gauss_candidate=float(np.linalg.norm(J@v)),skew_candidate=float(np.linalg.norm(W@v)),harmonic_candidate=float(np.linalg.norm(G@v)),compatibility_codimension=int(H.shape[0]-np.linalg.matrix_rank(H)),metric_inverse_bound=float(beta))

def gauss(t,k,z,p,T):
    # Wall h in orthonormal frame: coordinate h00=l,h0i=t*m_i,hij=t² J_ij.
    b=1/t;q=k/t;B=np.sqrt(1+b*b);l=p[0,0];j=np.trace(p[1:4,1:4]);m=p[0,3]
    dR=(z*z+4*b*z)*j+(3*b*z+6*b*b)*l-2j*q*(z+3*b)*m+q*q*(j-l-p[3,3])
    # Israel scalar Gauss identity from original constraint_detector_closure.
    dr=-T[0,0];dp=np.trace(T[1:4,1:4])/3
    return dR-6*dr/B+18*B*dp

def exact_controls():
    import sympy as S
    t=S.symbols('t',positive=True);k,z=S.symbols('k z');I=S.I
    h=S.Matrix(4,4,lambda a,b:S.Symbol('h%d%d'%(min(a,b),max(a,b))))
    E=S.diag(1,t,t,t);g=S.diag(-1,t*t,t*t,t*t);gi=g.inv();p=E*h*E;di=-gi*p*gi
    ix=range(4)
    def d(f,i,pert=False):
        return S.diff(f,t)+(z*f if pert else 0) if i==0 else (I*k*f if pert and i==3 else 0)
    def gam(a,b,c):
        return sum(gi[a,l]*(d(g[l,c],b)+d(g[l,b],c)-d(g[b,c],l))/2 for l in ix)
    C={(a,b,c):gam(a,b,c) for a in ix for b in ix for c in ix}
    A={(a,b,c):S.expand(sum(di[a,l]*(d(g[l,c],b)+d(g[l,b],c)-d(g[b,c],l))/2+gi[a,l]*(d(p[l,c],b,True)+d(p[l,b],c,True)-d(p[b,c],l,True))/2 for l in ix)) for a in ix for b in ix for c in ix}
    R=S.Matrix(4,4,lambda b,c:sum(d(C[a,b,c],a)-d(C[a,b,a],c)+sum(C[a,a,l]*C[l,b,c]-C[a,c,l]*C[l,b,a] for l in ix) for a in ix))
    R1=S.Matrix(4,4,lambda b,c:sum(d(A[a,b,c],a,True)-d(A[a,b,a],c,True)+sum(A[a,a,l]*C[l,b,c]+C[a,a,l]*A[l,b,c]-A[a,c,l]*C[l,b,a]-C[a,c,l]*A[l,b,a] for l in ix) for a in ix))
    j=S.trace(h[1:4,1:4]);l=h[0,0];q=k/t
    expect=(z*z+4*z/t)*j+(3*z/t+6/t**2)*l-2*I*q*(z+3/t)*h[0,3]+q*q*(j-l-h[3,3])
    assert S.simplify(S.trace(di*R+gi*R1)-expect)==0
    # Exact non-square Schur inverse with compatible and incompatible forcing.
    B=S.Matrix([[2,1],[1,3]]);C=S.Matrix([[2],[1]]);D=S.Matrix([[1,2],[0,1],[2,1]]);E=S.Matrix([3,4,2]);H=E-D*B.inv()*C
    A=B.row_join(C).col_join(D.row_join(E));v=S.Matrix([1,2,3]);f=A*v;g=f[2:,0]-D*B.inv()*f[:2,0];hp=(H.T*H).inv()*H.T
    assert hp*g==v[2:,0] and (S.eye(3)-H*hp)*g==S.zeros(3,1)
    assert (S.eye(3)-H*hp)*(g+S.Matrix([1,0,0]))!=S.zeros(3,1)
    return 3

def main():
    a=argparse.ArgumentParser();a.add_argument('--receipt',type=Path,required=True);a.add_argument('--w93-receipt',type=Path,required=True);a.add_argument('--allow-extracted',action='store_true');args=a.parse_args();pins=w93.pins(args.allow_extracted)
    old=json.loads(args.w93_receipt.read_text());assert hashlib.sha256(args.w93_receipt.read_bytes()).hexdigest()=='530ddf4691ca83bcd4f24819e67bccf2633e8cac0c672f0f929bf7cc642fe55a'
    controls=exact_controls();coeff=owner.coefficients();rows=[]
    for row in old['rows']:
        if row['branch_seed'] not in ('clock','fluid_large'):continue
        t,k=row['t'],row['k_comoving'];z=complex(*row['refined'][:2]);out=dict(t=t,k=k,seed=row['branch_seed'])
        for bc in ('incoming','dirichlet'):
            coarse=Joint(t,k,24,coeff,bc);fine=Joint(t,k,48,coeff,bc)
            # At original candidate and eight neighboring points; not a certified disk.
            pts=[z]+[z+(.02*a+.02j*b) for a in (-1,0,1) for b in (-1,0,1) if a or b]
            vals=[fine.joint(x) for x in pts];c=coarse.joint(z)
            out[bc]=dict(center=vals[0],coarse_center=c,min_sampled_joint=min(v['joint_sigma'] for v in vals),min_sampled_lower=min(v['sampled_lower'] for v in vals),min_sampled_harmonic_schur=min(v['harmonic_schur_sigma'] for v in vals),neighborhood=vals[1:])
        rows.append(out);print(t,k,row['branch_seed'],out['incoming']['center']['joint_sigma'],out['dirichlet']['center']['joint_sigma'],flush=True)
    fields=('joint_sigma','sampled_lower','harmonic_schur_sigma','inverse_residual')
    def rounded(v):return float(format(v,'.9g')) if isinstance(v,float) else v
    for row in rows:
        for bc in ('incoming','dirichlet'):
            d=row[bc];d['neighborhood']=[[rounded(v[key]) for key in fields] for v in d['neighborhood']]
            for key in ('center','coarse_center'):d[key]={k:rounded(v) for k,v in d[key].items()}
            for key in ('min_sampled_joint','min_sampled_lower','min_sampled_harmonic_schur'):d[key]=rounded(d[key])
    args.receipt.write_text(json.dumps(dict(pins=pins,panels=[24,48],neighborhood_columns=fields,offsets=[[.02*a,.02*b] for a in (-1,0,1) for b in (-1,0,1) if a or b],exact_controls=controls,rows=rows,scope='sampled frozen matrices; no interval or continuum admission',native_evolution=False,physical_admission=False),separators=(',',':'))+'\n')
if __name__=='__main__':main()

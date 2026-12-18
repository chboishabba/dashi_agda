"""W88 dipole quotient, exact split Green certificate and W69 archive audit."""
import argparse,hashlib,json,zipfile,math
from fractions import Fraction as F
from pathlib import Path
import sympy as s

ARCHIVE='10230abd5e14a03fd5c7692f0329ea598ebf2f6a120978098af32096f0bdcf9e'
PINS={3:'7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5',4:'e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44'}

def identities():
    r,t,r0=s.symbols('r t r0',positive=True);p=s.symbols('p')
    op=lambda u:-s.diff(r*r*s.diff(u,r),r)+2*u
    for v in (r,r**-2):assert s.simplify(op(v))==0
    # Dirichlet split, Green for measure r^2 dr: kernel inverse of -(r²u')'+2u.
    for a,b in [(r,r**-2-r/r0**3),(r-r0**3/r**2,r**-2)]:
        assert s.simplify(op(a))==s.simplify(op(b))==0
        assert s.simplify(r*r*(s.diff(a,r)*b-a*s.diff(b,r)))==3
    # Flat TT polar l=1 equations, a' +3a/r-2b/r=0, b'+3b/r-a/(2r)=0.
    assert s.factor((p+3)**2-1)==(p+2)*(p+4)
    # l=0 and axial l=1 both r^-3; exclude regular origin.
    assert s.simplify(s.diff(r**-3,r)+3*r**-3/r)==0
    # conformal TT divergence cancellation for arbitrary symmetric tracefree tensor.
    n=3;v=s.Matrix(s.symbols('v:3'));a,b,c,d,e=s.symbols('a b c d e');K=s.Matrix([[a,b,c],[b,d,e],[c,e,-a-d]])
    G=lambda i,j,k:int(i==j)*v[k]+int(i==k)*v[j]-int(j==k)*v[i]
    for j in range(n):
        z=-sum(v[i]*K[i,j]+sum(G(k,i,i)*K[k,j]+G(k,i,j)*K[i,k] for k in range(n)) for i in range(n))
        assert s.expand(z)==0
    return 10

def matrix():
    H=F('4.008');coer=1-H*F('.001');L=F(2);N=F('1.001');rho=F('.012508');m=F('.96');P=F('.224');v=F('.04')
    A0=4*F(22,7)*26*P**3*F('1.025')**2/3;D=4*F(22,7)*26*P**7/(7*m*m)
    a,b=F('.203'),F('.024');assert A0<L*(4*coer*a)**2
    rest=4*coer*b-F('.12726')/L;assert rest>0 and L*rest*rest>v*v
    dc,ec,de=F('.108'),F('.19'),F('1.281')
    assert L*dc*dc>16*D
    rest=ec-12*N*F('.01')/L-4*9*F('.05')*rho/m/L;assert rest>0 and L*rest*rest>(4*N*v)**2
    assert de*de>4*F('.410')
    c=s.Matrix([a,b]);M=s.Matrix([[1,-de/2],[-de/2,F('.9997')]])-8*N*c*c.T
    for i,x in enumerate((dc,ec)):
        ei=s.eye(2)[:,i];M-=x*(c*ei.T+ei*c.T)/2
    margin=F('.05');A=M-margin*s.eye(2);assert A[0,0]>0 and A.det()>0
    final=F('.049');assert margin>=final*(1+F('.04')/2) and F('.9997')*F('.0357')>=final*F('.04')
    return {'matrix':[[str(x) for x in M.row(i)] for i in range(2)],'shifted_minors':[str(A[0,0]),str(A.det())],'gradient_floor':str(margin),'massive_norm_floor':str(final),'potential_operator_cap':'41/100'}

def up(x):
    den=10**24;return F(math.ceil(x*den),den)

def coefficient(raw,mode):
    import check_engineered_gravity_w63_fastflow as b
    import check_engineered_gravity_w65_variation as f
    for mod,want in ((b,'08b233a5321ce2832710059a7a927ade21081a14'),(f,'4aab6207754c760ae8b36055698c459544adb47e')):
        z=Path(mod.__file__).read_bytes();assert hashlib.sha1(b'blob '+str(len(z)).encode()+b'\0'+z).hexdigest()==want
    assert hashlib.sha256(raw).hexdigest()==PINS[mode];data=json.loads(raw);n=data['steps'];assert n==2400 and len(data['rows'])==n and data['mode']==mode
    r0=F(3,8);split=int(r0*n);assert split==r0*n
    W=[];zedge=[]
    for i,row in enumerate(data['rows']):
        q,nu,u,z=[b.I.raw(*x)*scale for x,scale in zip(row,f.scales)];C,w,ec=[b.I.raw(*x) for x in row[4:]];N=b.ex(nu);m,mq=b.mass(q,w);p=m*b.sqrt(b.pos((ec/(N*m))**2-1));vol=4*b.pi*p**3/3
        W.append(up((C*N*N*mq*mq*vol).bounds()[1]))
        if i in (split-1,split):zedge.append(z.bounds()[1]);assert z.bounds()[1]<0
    # HS² bound with ordered cells, exact rational outward sums. Green integrand
    # G² r² t² = r^4/(9t²)*shape² for r<=t. Diagonal cell <= b_i²/9.
    results=[]
    for inner,lo,hi in ((True,0,split),(False,split,n)):
        total=F(0);prefix=F(0)
        for j in range(lo,hi):
            a,b=F(j,n),F(j+1,n);v=W[j]
            total+=up(v*v*b*b/(9*n*n))
            if j>lo:
                shape=(1-(a/r0)**3)**2 if inner else 1
                total+=up(2*prefix*v*shape/(9*a*a*n))
            shape=1 if inner else (1-(r0/b)**3)**2
            prefix+=up(v*b**4*shape/n)
        # h radial energy >= sqrt(Fmin) flat energy, potential weight <= 1/sqrt(Fmin).
        cap=F('.410');assert total<(cap*F('.999'))**2
        results.append({'side':'inner' if inner else 'outer','hs_squared_flat_upper':str(total),'hs_physical_upper_display':math.sqrt(float(total))/.999})
    return {'mode':mode,'cells':n,'tube_sha256':PINS[mode],'translation_flux_upper':list(map(str,zedge)),'split_radius':str(r0),'bounds':results}

def audit(path):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==ARCHIVE
    with zipfile.ZipFile(path) as z:
        assert z.testzip() is None;manifest=json.loads(z.read('SHA256.json'));assert len(manifest)==29
        assert set(z.namelist())==set(manifest)|{'SHA256.json','README.txt'}
        for name,digest in manifest.items():assert hashlib.sha256(z.read(name)).hexdigest()==digest,name
        modes=[coefficient(z.read(f'mode{m}/tubes.json'),m) for m in (3,4)]
    return {'archive_sha256':ARCHIVE,'archive_git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'members':31,'manifest_hashes_verified':len(manifest),'modes':modes}

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--archive',type=Path);a=p.parse_args()
    out={'identities':identities(),'dipole':matrix(),'archive':audit(a.archive) if a.archive else None,'physical_admission':False,'full_evolution':False}
    data=json.dumps(out,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()

"""Original F8 source: independent gauge jets and signed Bianchi defect split.
Uses W99 exact finite spline/rounded quadrature model. No source projection.
The TT holonomic witness is a diagnostic intermediate, never the source.
"""
import argparse, hashlib, json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import check_engineered_gravity_w99_bulk_interval as W
J,iv,SIG=W.J,W.iv,W.SIG
I=range(5)


def zeros(shape): return np.full(shape,J(),object)
def val(A): return np.array([a.v for a in A.flat],object).reshape(A.shape)
def js(A): return np.array([J(a) for a in A.flat],object).reshape(A.shape)
def frac(a): return F(float(a))
def phase(a): return J(iv.j*W.num(a))
def trace(A): return sum((SIG[i]*A[i,i] for i in I),J())
def eta(a):
    A=zeros((5,5))
    for i in I: A[i,i]=a*SIG[i]
    return A
def trprod(A,B): return sum((A[i,j]*B[j,i] for i,j in np.ndindex((5,5))),J())
def sym(A): return (A+A.T)/2


def jet(k,A,g):
    # Rational TT witness must NOT round back to binary64 in W99.jets.
    f,ft,fz,ftt,ftz,fzz=g;ik=[phase(v) for v in k];a=zeros((5,5))
    for i,j in np.ndindex((3,3)): a[i+1,j+1]=J(A[i,j])
    d=[ft,*[v*f for v in ik],fz];dd=zeros((5,5));dd[0,0]=ftt;dd[0,4]=dd[4,0]=ftz;dd[4,4]=fzz
    for i in range(3):
        dd[0,i+1]=dd[i+1,0]=ik[i]*ft;dd[4,i+1]=dd[i+1,4]=ik[i]*fz
        for j in range(3): dd[i+1,j+1]=ik[i]*ik[j]*f
    return a*f,np.array([a*v for v in d],object),np.array([[a*dd[i,j] for j in I] for i in I],object)


def tt(k,A):
    p=np.array(k,object);A=sym(A);r=p@p;P=np.eye(3,dtype=object)
    if r: P=P-np.outer(p,p)/r
    else: r=0
    Q=P@A@P-P*(sum((P@A)[i,i] for i in range(3))/F(2 if r else 3))
    assert sum(Q[i,i] for i in range(3))==0 and all(x==0 for x in Q@p)
    return Q


def hol(g):
    f,T,z,TT,Tz,zz=g
    # Four free third scalar jets, same value and declared first/second jets.
    return [J(f.v,T.v,z.v),J(T.v,TT.v,Tz.v),J(z.v,Tz.v,zz.v),
            J(TT.v,TT.t,TT.n),J(Tz.v,TT.n,zz.t),J(zz.v,zz.t,zz.n)]


def coords(g,z,t):
    B=iv.sqrt(1+W.num(t)**2);b=iv.sqrt(1+z.v*z.v);d=B*z.v/b;e=b/z.v
    return [J(x.v,B*x.t+x.n,d*x.t+e*x.n) for x in g]


def background(z):
    return np.array([[[J(-(int(a==m)*int(b==4)+int(a==b)*int(m==4))+(SIG[m]*SIG[a] if m==b and a==4 else 0))/z for b in I] for a in I] for m in I],object)


def deriv(A,k):
    return np.array([np.array([x.t for x in A.flat],object).reshape(A.shape),
                     *[val(A)*phase(v).v for v in k],
                     np.array([x.n for x in A.flat],object).reshape(A.shape)],object)


def cov2(A,k,z):
    a=val(A);C=[val(x) for x in background(z)];d=deriv(A,k)
    return np.array([d[m]-C[m].T@a-a@C[m] for m in I],object)


def div(A,k,z):
    c=cov2(A,k,z)
    return np.array([z.v*z.v*sum(SIG[a]*c[a,a,b] for a in I) for b in I],object)


def rev(A): return A-eta(trace(A)/2)
def ric(P,Q,z): return sym(W.ordered(P,Q,z)+W.ordered(Q,P,z))/2


def linear(P,z):
    _,d,dd=P
    return -(sum((dd[a,a]*SIG[a] for a in I),zeros((5,5)))-d[4]*3/z)/2


def work(P,M,k,z):
    H,dH,_=P;H=val(H);m=val(M);C=val(W.conn(dH));C[4]+=H/z.v
    cov=cov2(M,k,z);b=[]
    for i in I:
        b.append(z.v*z.v*(sum(SIG[a]*SIG[c]*H[a,c]*cov[c,a,i] for a in I for c in I)
                    +sum(SIG[a]*(C[l,a,a]*m[l,i]+C[l,a,i]*m[a,l]) for a in I for l in I)))
    return np.array(b,object)


def donor(P,Q,p,q,z):
    L=linear(P,z);M=linear(Q,z);k=[a+b for a,b in zip(p,q)]
    corr=eta((trprod(P[0],M)+trprod(Q[0],L))/2)
    return (work(P,M,q,z)+work(Q,L,p,z)-div(corr,k,z))/2


def ordered_gauge(P,Q,z):
    # Original relative harmonic covector and declared symmetric gradient,
    # differentiating BOTH with independent W99 lanes.
    H,dH,_=P;G,dG,ddG=Q;C=background(z)
    def part(c,A): return C[c].T@A+A@C[c]+A*(2*int(c==4))/z
    K=np.array([dG[c]-part(c,G) for c in I],object)
    dK=np.array([[ddG[a,c]-part(c,dG[a])+part(c,G)*int(a==4)/z for c in I] for a in I],object)
    def contract(A,B):
        return np.array([sum((SIG[c]*SIG[d]*A[c,d]*(-B[c,b,d]+B[b,c,d]/2) for c in I for d in I),J()) for b in I],object)
    V=contract(H,K);dV=np.array([contract(dH[a],K)+contract(H,dK[a]) for a in I],object)
    return V,sym(dV-np.array([C[a].T@V for a in I],object))


def gauge(P,Q,z,k):
    V,S=ordered_gauge(P,Q,z);v,s=ordered_gauge(Q,P,z);V=(V+v)/2;S=(S+s)/2
    dv=deriv(V,k);C=[val(x) for x in background(z)];actual=sym(dv-np.array([c.T@val(V) for c in C],object))
    return V,S,actual-val(S)


def one(p,q,A,G,g,h,z,k):
    p,q,k=[list(map(frac,v)) for v in (p,q,k)];A,G=[np.array([[frac(x) for x in row] for row in a],object) for a in (A,G)]
    pair_k=[a+b for a,b in zip(p,q)];At,Gt=tt(p,A),tt(q,G)
    P,Q=jet(p,A,g),jet(q,G,h);Pt,Qt=jet(p,At,g),jet(q,Gt,h)
    Ph,Qh=jet(p,At,hol(g)),jet(q,Gt,hol(h))
    raw=ric(P,Q,z);witness=ric(Pt,Qt,z);closed=ric(Ph,Qh,z)
    off=donor(Ph,Qh,p,q,z)
    contact=div(rev(witness),pair_k,z)-div(rev(closed),pair_k,z)
    # Exact bilinear defect rather than subtracting large rounded sources.
    pol=div(rev(ric(jet(p,A-At,g),Q,z)+ric(Pt,jet(q,G-Gt,h),z)),pair_k,z)
    R=val(rev(raw));dk=[a-b for a,b in zip(k,pair_k)]
    phase_error=np.array([z.v*z.v*sum(phase(dk[i]).v*R[i+1,j] for i in range(3)) for j in I],object)
    direct=div(rev(raw),k,z);pred=off+contact+pol+phase_error
    V,S,gd=gauge(P,Q,z,k);reduced=div(rev(raw-S),k,z);gb=div(rev(S),k,z)
    return dict(raw=raw,V=V,S=S,raw_bianchi=direct,off_shell=off,contact=contact,polarization=pol,phase=phase_error,
                donor_defect=div(rev(closed),pair_k,z)-off,split_defect=direct-pred,gauge_contact=gd,
                gauge_bianchi=gb,reduced_bianchi=reduced,reduced_defect=reduced-direct+gb)


def enclosure(A):
    return {part:np.array([W.bounds(getattr(v,part)) for v in A.flat]).reshape(A.shape+(2,)).tolist() for part in ('real','imag')}
def contains_zero(A):
    return all(getattr(x,p).a<=0<=getattr(x,p).b for x in A.flat for p in ('real','imag'))
def size(A): return max(abs(complex(float(x.real.mid),float(x.imag.mid))) for x in A.flat)
def encode(D): return {k:(W.enc(v) if k in ('raw','V','S') else enclosure(v)) for k,v in D.items()}


def controls():
    # Independent polynomial Fourier jets at T=0,z=1. Six scalar values
    # and four third derivatives chosen directly from polynomials.
    p=[1,0,0];q=[0,2,0];k=[1,2,0];A=np.diag([0,1,-1]);G=np.diag([1,0,-1])
    g=hol([J(2),J(3),J(4),J(5,7,11),J(6),J(8,13,17)])
    h=hol([J(1),J(2),J(3),J(4,5,6),J(5),J(7,8,9)])
    z=J(1,0,1);a=one(p,q,A,G,g,h,z,k)
    for name in ('donor_defect','split_defect','reduced_defect','contact','polarization','phase','gauge_contact'): assert contains_zero(a[name]),(name,enclosure(a[name]))
    assert size(a['off_shell'])>0 and size(val(a['V']))>0
    # Deliberately break all three consistency channels without changing
    # the input source; the signed split must still close.
    bad=list(g);bad[0]=J(g[0].v,g[0].t+1,g[0].n-2);bad[4]=J(g[4].v,g[4].t+3,g[4].n)
    Ab=A.astype(float);Ab[0,0]=.125;kb=[1,2,.25]
    b=one(p,q,Ab,G,bad,h,z,kb)
    for name in ('donor_defect','split_defect','reduced_defect'): assert contains_zero(b[name]),(name,enclosure(b[name]))
    for name in ('contact','polarization','phase','gauge_contact'): assert size(b[name])>1e-6,(name,size(b[name]))
    # Original frame derivative vs independent coordinate divergence.
    X=[J(.1,.2,.3),J(.2,.3,.4),J(.3,.4,.5),J(.1,.1,.1),J(.2,.2,.2)]
    g,z,Fm=W.geometry(1.,0.,1.,X);h,_,_=W.geometry(1.,0.,2.,X)
    p=[1,0,0];q=[-1,0,2];A=np.diag([0,1,-1]);G=np.diag([1,-1,0]);k=[0,0,2]
    raw=ric(W.jets(p,A,g),W.jets(q,G,h),z);direct=np.array(W.bianchi(1.,0.,2.,Fm.T@raw@Fm),object)
    c=one(p,q,A,G,coords(g,z,1.),coords(h,z,1.),J(z.v,0,1),k)
    assert contains_zero(direct-val(Fm).T@c['raw_bianchi'])
    return dict(grouped_controls=3,deliberate_defect_magnitudes={name:size(b[name]) for name in ('contact','polarization','phase','gauge_contact')},raw_frame_weld=True)


def git_blob(path):
    b=Path(path).read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def replay(source,shared,index,start,count):
    import check_f8_original_retarded_all_sector as owner
    from check_f8_shared_history import digest
    root=Path(__file__).parent
    for name,pin in {'check_engineered_gravity_w99_bulk_interval.py':'bcc425bf8aac972471e9029df86f2e1ce329ebef','check_f8_original_retarded_all_sector.py':'02de72db39ea27abb598d0f586399f9d1ce3e839','check_f8_pair_bianchi_transport.py':'d99733578c49a884d7ca5743d6dedb4380947a45','check_f8_quadratic_relative_harmonic.py':'0b9717f24631600f0b30f857ac80eb2268b68990'}.items(): assert git_blob(root/name)==pin,name
    owner.pins();s0,h0=sha(source),sha(shared)
    with np.load(source,allow_pickle=False) as f: data={k:f[k] for k in f.files}
    with np.load(shared,allow_pickle=False) as f: h={k:f[k] for k in f.files if k not in ('spec','payload_sha256')};saved=str(f['payload_sha256']);spec=json.loads(str(f['spec']))
    cfg=json.loads(str(data['config']));assert str(data['identity'])==owner.identity(cfg);assert saved==digest(h)==cfg['shared_history_digest']
    capture={k:cfg[k] for k in ('K','cells','nh','nodes','end')};assert spec['config']==capture and spec['identity']==owner.identity(capture)
    ts,ks,ns=data['t'],data['k'],data['n'];shape=(len(ts),len(ks),len(ns));assert data['Q'].shape==shape+(5,5) and data['gauge_quadratic'].shape==shape+(5,) and data['gauge_gradient'].shape==shape+(5,5)
    assert len(ts)==cfg['source_times'] and len(ns)==cfg['normal_cells']+1
    i,j,l=np.unravel_index(index,shape);t,k,n=map(float,(ts[i],ks[j],ns[l]));rot=data['rotation'];assert np.array_equal(rot,np.array(cfg['rotation']))
    X=W.time_normal(h['clock'],np.linspace(0,.5,h['states'].shape[-1]),h['states'],t,n);Q=rot.T@np.diag([0.,1.,-1.])@rot;table=owner.kernel_tables(cfg['K'],k,cfg['nodes'],Q)
    assert 0<=start<=len(table) and 1<=count<=64 and (start<len(table) or not len(table));end=min(len(table),start+count)
    gs=[]
    for r,x in zip(h['kh'],X): g,z,Fm=W.geometry(t,n,r,x);gs.append(coords(g,z,t))
    ip=W.Spline(h['kh']);cache={}
    def at(r):
        r=float(r)
        if r not in cache: cache[r]=[sum((g[i]*W.num(w) for g,w in zip(gs,ip.weights(r,0)) if w),J()) for i in range(6)]
        return cache[r]
    out=None
    for p,q,w,rp,rq,A,G in table[start:end]:
        d=one(p,q,A,G,at(rp),at(rq),J(z.v,0,1),[0,0,k])
        for key in ('donor_defect','split_defect','reduced_defect'): assert contains_zero(d[key]),(key,start)
        # Return original Poincare lanes plus frame-covector residuals.
        d={key:(v*J(float(w)) if key in ('raw','V','S') else v*W.num(float(w))) for key,v in d.items()}
        out=d if out is None else {key:out[key]+v for key,v in d.items()}
    if out is None:
        z0=J();out={key:(zeros((5,5)) if key in ('raw','S') else zeros((5,)) if key=='V' else val(zeros((5,5))) if key=='gauge_contact' else val(zeros((5,)))) for key in ('raw','V','S','raw_bianchi','off_shell','contact','polarization','phase','donor_defect','split_defect','gauge_contact','gauge_bianchi','reduced_bianchi','reduced_defect')}
    assert (s0,h0)==(sha(source),sha(shared))
    # Frame transform V and S values/independent derivatives only after
    # converting the coordinate lanes back to original t,n lanes.
    B=iv.sqrt(1+W.num(t)**2);b=iv.sqrt(1+z.v*z.v);d=B*z.v/b;e=b/z.v;det=B*e-d
    def back(A): return np.array([J(x.v,(e*x.t-x.n)/det,(-d*x.t+B*x.n)/det) for x in A.flat],object).reshape(A.shape)
    raw=Fm.T@back(out['raw'])@Fm;V=Fm.T@back(out['V']);S=Fm.T@back(out['S'])@Fm
    mid=lambda A:np.array([complex(float(x.v.real.mid),float(x.v.imag.mid)) for x in A.flat]).reshape(A.shape)
    compare=None
    if start==0 and end==len(table): compare={key:float(np.max(abs(mid(v)-data[key][i,j,l]))) for key,v in [('Q',raw),('gauge_quadratic',V),('gauge_gradient',S),('Q_reduced',raw-S)]}
    # Independent W99 frame divergence weld on this same partial sum.
    for v,key in ((raw,'raw_bianchi'),(S,'gauge_bianchi'),(raw-S,'reduced_bianchi')):
        assert contains_zero(np.array(W.bianchi(t,n,k,v),object)-val(Fm).T@out[key]),key
    out['raw'],out['V'],out['S']=raw,V,S
    for key in out:
        if key not in ('raw','V','S'): out[key]=val(Fm).T@out[key]@val(Fm) if key=='gauge_contact' else val(Fm).T@out[key]
    return dict(source_sha256=s0,shared_sha256=h0,identity=str(data['identity']),checker_sha256=sha(__file__),index=index,row_total=int(np.prod(shape)),pair_start=start,pair_end=end,pair_total=len(table),t=t,k=k,n=n,lanes=encode(out),full_row_packet_midpoint_discrepancy=compare,source_admission=False,physical_admission=False)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--shared',type=Path);p.add_argument('--index',type=int);p.add_argument('--pair-start',type=int,default=0);p.add_argument('--pair-count',type=int,default=1);a=p.parse_args()
    if (a.source is None)!=(a.shared is None) or (a.source is None)!=(a.index is None):p.error('source, shared and index together')
    out=dict(controls=controls() if a.source is None else None,actual=replay(a.source,a.shared,a.index,a.pair_start,a.pair_count) if a.source else None,source_admission=False,physical_admission=False)
    tmp=a.receipt.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+'\n');tmp.replace(a.receipt);print('W105',out['controls'] or (out['actual']['pair_start'],out['actual']['pair_end']),flush=True)
if __name__=='__main__': main()

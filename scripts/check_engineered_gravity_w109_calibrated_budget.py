"""Calibrated W108 represented subsidiary/physical residual budget.
Conditional on the smooth W104/W106 reduced solution and actual corner data.
Not a native, continuum or physical-source admission certificate.
"""
import argparse,hashlib,json,math
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import check_engineered_gravity_w108_cell_budget as W
import run_engineered_gravity_w108_cell_local as runner
iv=W.iv
RATE=47


def num(x):
    x=F(x);return iv.mpf(x.numerator)/x.denominator

def upper(x):return W.upper(x)

def blob(p):
    b=Path(p).read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()


def envelope(bands):
    """Each band has a constant-in-time upper density from cell hulls.
    The initial budget appears exactly once. Widths are exact rationals.
    """
    assert bands;E=num(bands[0]['initial_bulk_energy'])+num(bands[0]['initial_wall_energy_upper']);start=E;integral=iv.mpf(0);gap=iv.mpf(0);local=iv.mpf(0);rows=[]
    for i,b in enumerate(bands):
        h=num(b['width']);assert h.a>0
        assert i==0 or not ('initial_bulk_energy' in b or 'initial_wall_energy_upper' in b)
        assert all(math.isfinite(v) and v>=0 for key,v in b.items() if key!='width')
        q=(num(b['forcing_l2_sq'])/2+num(b['robin_t_l2_sq']))/h
        growth=iv.exp(RATE*h);phi=(growth-1)/RATE
        integ=phi*E+q*(phi-h)/RATE
        end=growth*E+phi*q
        G=num(b['physical_source_l2_sq']);integral+=integ;gap+=G
        local+=(iv.sqrt(16*integ/3)+iv.sqrt(G))**2
        rows.append(dict(width=float(b['width']),energy_start=upper(E),energy_end=upper(end),energy_time_integral=upper(integ),forcing_density=upper(q),source_gap_l2_sq=upper(G)))
        E=end
    # Both global Minkowski and bandwise Minkowski are valid upper bounds.
    whole=(iv.sqrt(16*integral/3)+iv.sqrt(gap))**2
    return dict(rate=RATE,initial_energy_upper=upper(start),energy_sup_upper=upper(E),energy_time_integral_upper=upper(integral),harmonic_gradient_l2_sq_upper=upper(16*integral/3),source_gap_l2_sq_upper=upper(gap),ricci_residual_l2_sq_upper=min(upper(whole),upper(local)),bands=rows,source_admission=False,physical_admission=False)


def bands_from_rows(rows,pin,ts):
    # Reuse canonical W108 disjoint coverage validation, not a new ledger rule.
    aggregate=runner.collect(rows,pin);nt,nk,nn,st,sn=pin['shape'];assert len(ts)==nt+1
    groups=[[[] for _ in range(nt*st)] for _ in range(nk)]
    for r in rows:
        a=r['actual'];i,j,l,it,inn=a['index'];groups[j][i*st+it].append(a['budget'])
    out=[]
    for j in range(nk):
        bb=[]
        for bi,g in enumerate(groups[j]):
            assert len(g)==nn*sn;i,it=divmod(bi,st);v=W.assemble(g);v['width']=(F(float(ts[i+1]))-F(float(ts[i])))/st;bb.append(v)
        out.append(envelope(bb))
    return aggregate,out


def corner(data,j):
    """Necessary zero-state smooth metric corner tests; no tolerance promotion.
    Point values and exact not-a-knot time derivatives of stored samples.
    """
    T=W.W.Spline(data['t']);ts=data['t'];ns=data['n'];assert T.x[0]==1 and F(float(ns[-1]))==F(1,8)
    def lift(A):
        A=np.asarray(A);return np.array([iv.mpc(num(F(float(x.real))),num(F(float(x.imag)))) for x in A.flat],object).reshape(A.shape)
    def dt(A):
        weights=T.weights(T.x[0],1);return sum((lift(a)*num(w) for a,w in zip(A,weights) if w),np.full(A.shape[1:],iv.mpc(0),object))
    C=lift(data['C'][0,j]);Ct=dt(data['C'][:,j]);R=lift(data['R'][0,j]);Q=lift(data['Q_reduced'][0,j]);V=lift(data['gauge_quadratic'][0,j]);Vt=dt(data['gauge_quadratic'][:,j]);E=np.diag(W.SIG);E4=E[:4,:4]
    def tr(A,e):return sum(e[a,a]*A[a,a] for a in range(len(e)))
    def trace_reverse(A):return A-E*tr(A,E)/2
    def extrinsic(A):return E4@A+A.T@E4
    dn=extrinsic(C);dd=np.full((4,4),iv.mpc(0),object)
    dd[0,0]=-R[0]
    for a in range(1,4):dd[a,a]=R[0];dd[0,a]=-R[a];dd[a,0]=R[a]
    dnt=2*E4@(-3*dd+np.eye(4)*sum(dd[a,a] for a in range(4)))+extrinsic(Ct)
    L=np.eye(5);L[:,0]=[1,0,0,0,1];L[:,4]=[1,0,0,0,-1]
    free=(L.T@trace_reverse(Q[-1])@L)[:4,:4];N=W.geo(W.J(1),W.J(F(1,8)))[1].v
    lanes=dict(inner_normal=np.r_[dn.ravel(),tr(dn,E4)-2*V[0,4]],inner_normal_t=np.r_[dnt.ravel(),tr(dnt,E4)-2*Vt[0,4]],inner_mixed_acceleration=Q[0,:4,4],outer_harmonic=V[-1],outer_free_t=free,outer_harmonic_t=Vt[-1]+trace_reverse(Q[-1])[0]*(2*N),initial_harmonic_normal_t=np.array([Vt[0,4]+2*Q[0,0,4]],object))
    def classification(A):
        z=[x for a in A.flat for x in (a.real,a.imag)]
        if any(x.a>0 or x.b<0 for x in z):return 'incompatible_nonzero'
        if all(x.a==0 and x.b==0 for x in z):return 'exact_zero_represented'
        return 'not_decided'
    return {k:dict(status=classification(a),lanes=W.bounds(a)) for k,a in lanes.items()}


def consume(source,work):
    import check_f8_original_retarded_all_sector as owner
    root=Path(__file__).resolve().parent;assert blob(owner.__file__)=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins()
    # Use the committed canonical W108 and W99 owners, not a local transcription.
    files={'checker_sha256':root/'check_engineered_gravity_w108_cell_budget.py','runner_sha256':root/'run_engineered_gravity_w108_cell_local.py','spline_sha256':root/'check_engineered_gravity_w99_bulk_interval.py','source_sha256':source}
    wants={'checker_sha256':'84a7bda21e87108f84f5b3674118d91621bcb16b','runner_sha256':'7c7e90ebf313de599c6d01f92da57eca786698f6','spline_sha256':'bcc425bf8aac972471e9029df86f2e1ce329ebef'}
    for key,want in wants.items():assert blob(files[key])==want,key
    ledger=json.loads((work/'ledger.json').read_text());pin=ledger['pin'];assert ledger['status']=='represented_cell_coverage_complete' and not ledger['source_admission'] and not ledger['physical_admission'];assert json.loads((work/'identity.json').read_text())==pin
    def stable():assert all(W.sha(p)==pin[k] for k,p in files.items())
    stable()
    with np.load(source,allow_pickle=False) as f:data={k:f[k] for k in f.files}
    assert str(data['identity'])==pin['identity']==owner.identity(json.loads(str(data['config'])))
    ts,ks,ns=data['t'],data['k'],data['n'];assert pin['shape']==[len(ts)-1,len(ks),len(ns)-1,2**pin['level'],2**pin['level']] and pin['total']==math.prod(pin['shape'])
    assert len(list(work.glob('cell-*.json')))==pin['total'] and ledger['next_cell']==pin['total']
    rows=[json.loads((work/('cell-%08d.json'%i)).read_text()) for i in range(pin['total'])]
    aggregate,out=bands_from_rows(rows,pin,ts);assert aggregate==ledger['per_mode_budgets']
    for j,m in enumerate(out):m.update(k=float(ks[j]),zero_state_corners=corner(data,j))
    stable();return dict(pin=pin,mode_budgets=out,scope='conditional smooth represented cubic lift subsidiary energy and Ricci residual bound; necessary zero-state corner tests only',source_admission=False,physical_admission=False)


def controls(owner_slice=None):
    # Rational geometry and coefficient/energy constants, independent of k.
    assert F(1,1)+F(1,126)<F(65,64) and F(8,63)<F(1,7)
    assert 1+F(17,16)**2<F(9,4) and F(17,16)*F(65,64)<F(11,10) and 1-F(3,2)*F(1,7)>F(3,4)
    assert F(6,7)>F(4,5) and F(4,3)**2+4<F(25,4) and 3/F(11,10)>2
    assert F(5,4)+1+3*F(25,4)+4+4==29
    assert 7**2*2<10**2 and 93**2<17**2*32 and F(10)+5+17+F(1,2)+1<F(34)
    assert F(34)*F(4,3)+1<47 and 2*(1+3*F(25,4))<64
    # Verify explicit independent covector operator against W106 derivative oracle.
    from check_engineered_gravity_w106_subsidiary_source import geo,connections,gauge_jet
    rng=np.random.default_rng(109);err=0.;count=0
    for t in (1.,1.025,1.05):
      for n in (0.,.063,.125):
       for k in (0.,32.,4096.):
        u,ut,un,utt,utn,unn=rng.normal(size=(6,5))+1j*rng.normal(size=(6,5));a,c,N,Nt,Nn,_=geo(t,n);C,Ct,Cn=connections(t,n);M=-C.transpose(0,2,1);Mt=-Ct.transpose(0,2,1);I=np.eye(5)
        Z=-Mt[0]/N-M[0]@M[0]+sum(M[j]@M[j] for j in (1,2,3))-3/a*M[0]-4*I
        wave=-utt/N**2+unn-k*k/a**2*u+(Nt/N**3-3/(a*N))*ut-2*M[0]@ut/N+(Nn/N-3*c/a)*un+2j*k/a*M[3]@u+Z@u
        got=gauge_jet(t,k,n,u,ut,un,utt,utn,unn)[3];err=max(err,float(np.max(abs(wave-got))));np.testing.assert_allclose(wave,got,atol=5e-8,rtol=2e-12);count+=1
    # Manufactured positive budgets: compare exact constant envelope to ODE.
    b=[dict(width=F(1,40),initial_bulk_energy=1.,initial_wall_energy_upper=0.,forcing_l2_sq=.05,robin_t_l2_sq=.025,physical_source_l2_sq=.002),dict(width=F(1,40),forcing_l2_sq=.1,robin_t_l2_sq=.05,physical_source_l2_sq=.003)]
    out=envelope(b);expected=1.;integ=0.
    for z,r in zip(b,out['bands']):
        h=float(z['width']);q=(z['forcing_l2_sq']/2+z['robin_t_l2_sq'])/h;ph=math.expm1(RATE*h)/RATE;integ+=ph*expected+q*(ph-h)/RATE;expected=math.exp(RATE*h)*expected+ph*q
        assert r['energy_end']>=expected*(1-1e-14)
    assert out['energy_time_integral_upper']>=integ*(1-1e-14) and out['ricci_residual_l2_sq_upper']>0
    # Corner refusal tests: original represented zero and independent injected defects.
    data=dict(t=np.array([1.,1.0125,1.025,1.05]),n=np.array([0.,.04,.08,.125]),C=np.zeros((4,1,4,4),complex),R=np.zeros((4,1,4),complex),Q_reduced=np.zeros((4,1,4,5,5),complex),gauge_quadratic=np.zeros((4,1,4,5),complex))
    assert all(v['status']=='exact_zero_represented' for v in corner(data,0).values())
    data['C'][0,0,0,0]=1;data['R'][0,0,1]=1;data['Q_reduced'][0,0,0,0,4]=1;data['gauge_quadratic'][0,0,-1,0]=1
    c=corner(data,0);assert all(c[k]['status']=='incompatible_nonzero' for k in ('inner_normal','inner_normal_t','inner_mixed_acceleration','outer_harmonic','outer_harmonic_t'))
    # Exercise complete per-mode/time-band coverage with W108's actual schema.
    pin=dict(source_sha256='s',identity='i',total=4,level=0,shape=[2,1,2,1,1]);rows=[]
    for i in range(4):
        t,j,n,it,inn=np.unravel_index(i,pin['shape']);bud=dict(forcing_l2_sq=.025,physical_source_l2_sq=.001)
        if t==0:bud['initial_bulk_energy']=.5
        if n==0:
            bud.update(robin_l2_sq=.01,robin_t_l2_sq=.025,robin_sup_sq=.4)
            if t==0:bud['initial_wall_energy_upper']=0.
        rows.append(dict(source_admission=False,physical_admission=False,actual=dict(source_sha256='s',identity='i',flat_index=i,total=4,level=0,index=list(map(int,(t,j,n,it,inn))),budget=bud)))
    a,b=bands_from_rows(rows,pin,[1.,1.025,1.05]);assert len(b)==1 and len(b[0]['bands'])==2 and a[0]['forcing_l2_sq']>=.1
    try:bands_from_rows(rows[:-1],pin,[1.,1.025,1.05])
    except AssertionError:pass
    else:raise AssertionError('incomplete cell coverage accepted')
    wall_count=0;wall_error=0.
    if owner_slice:
        from check_engineered_gravity_w106_subsidiary_source import owner_fixture
        material,boundary=owner_fixture(owner_slice)
        for k in (0.,3.,32.):
            for _ in range(3):
                C=rng.normal(size=(4,4));Ct=rng.normal(size=(4,4));R=rng.normal(size=4);V=rng.normal(size=5);Vt=rng.normal(size=5);p=np.zeros((5,5));m=np.zeros(4);acc=boundary(1.,k,p,p,m,m,C,R)[1]
                data['C'][:,0]=C+(data['t']-1)[:,None,None]*Ct;data['R'][:,0]=R;data['gauge_quadratic'][:,0]=V+(data['t']-1)[:,None,None]*Vt;data['Q_reduced'][:]=0
                v=corner(data,0)['inner_normal_t']['lanes'];r=np.array(v['real']);want=r[:,0]/2+r[:,1]/2
                def normal(s):
                    dn=boundary(1+s,k,p,p,s*s*acc/2,s*acc,C+s*Ct,R)[0].copy();dn[4,4]-=2*(V[4]+s*Vt[4]);return np.r_[dn[:4,:4].ravel(),dn[4,4]]
                eps=1e-5;got=(normal(-2*eps)-8*normal(-eps)+8*normal(eps)-normal(2*eps))/(12*eps);np.testing.assert_allclose(got,want,atol=3e-8,rtol=2e-8);wall_error=max(wall_error,float(np.max(abs(got-want))));wall_count+=1
    return dict(coefficient_controls=6,operator_fixtures=count,max_wave_discrepancy=err,corner_refusals=5,coverage_controls=2,original_wall_corner_fixtures=wall_count,max_wall_corner_discrepancy=wall_error,manufactured_envelope=out)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--w108-work',type=Path);p.add_argument('--owner-slice',type=Path);a=p.parse_args();assert bool(a.source)==bool(a.w108_work)
    out=dict(controls=None if a.source else controls(a.owner_slice),actual=consume(a.source,a.w108_work) if a.source else None,source_admission=False,physical_admission=False)
    tmp=a.receipt.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+'\n');tmp.replace(a.receipt);print('W109',out['controls'] or len(out['actual']['mode_budgets']),flush=True)
if __name__=='__main__':main()

"""Independent reference and exact checks. Optional archived source via --archive."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse,json,time
import numpy as np
from atmospheric_tail_core import RegionalTailReactive, MatrixFreeMaxwell
from atmospheric_adaptive_core import AdaptiveReactive
from atmospheric_plasma_core import affordable_extent
from check_atmospheric_local_operator_controls import mesh

def exact_checks():
    n=0
    for a,b,c,d,k in product(range(-2,3),range(-2,3),range(-2,3),range(-2,3),[F(0),F(1,3),F(1,2),F(1)]):
        # Pair diffusion preserves sum and is l1 nonexpansive.
        p=(1-k)*a+k*b;q=k*a+(1-k)*b;r=(1-k)*c+k*d;s=k*c+(1-k)*d
        assert p+q==a+b and abs(p-r)+abs(q-s)<=abs(a-c)+abs(b-d);n+=1
    # Positive-budget convex clipping modulus, exact quadratic/linear costs.
    m=0
    for a,b,H,J in product([.1,.5,1.,2.],[.1,.5,1.,2.],[.05,.1,.25,.5],[.05,.1,.25,.5]):
        x=affordable_extent(1,H,lambda t:a*t*t);y=affordable_extent(1,J,lambda t:b*t*t)
        assert abs(x-y)<= (abs(a-b)+abs(H-J))/min(H,J)+1e-14;m+=1
    return n,m

def copy_state(a,b):
    for k in ['pop','D','B','m','heat','external']:setattr(b,k,getattr(a,k).copy())

def run(nx,nz,source,seed,budgets):
    G,C,_=mesh(nx,nz);results=[]; histories={}
    ref=AdaptiveReactive(nx,nz,G,C,[seed],.15,adaptive=False)
    start=time.perf_counter();ref_states=[]
    for t,I in enumerate(source):
        ref.step(I,t);ref_states.append([getattr(ref,k).copy() for k in ['pop','D','B','heat','m']])
    dense_time=time.perf_counter()-start
    for budget in budgets:
        a=RegionalTailReactive(nx,nz,G,C,[seed],.15,budget=budget);shadow=RegionalTailReactive(nx,nz,G,C,[seed],.15,budget=0)
        hist=[];init=a.total();W=0.;gauss=energy=maxerr=0.;stage_ratio=0.;stage_max=0.;time_s=0.
        for t,I in enumerate(source):
            copy_state(a,shadow);shadow.diffuse()
            start=time.perf_counter();diff,err=a.diffuse();time_s+=time.perf_counter()-start
            cert=a.certificates[-1];errs=[float(np.sum(abs(getattr(a,k)-getattr(shadow,k)))) for k in ['pop','D','m','heat']]
            for actual,bound in zip(errs,[cert['bound'],cert['displacement_bound'],cert['hodge_bound'],cert['heat_bound']]):assert actual<=bound+2e-12,(actual,bound)
            if cert['bound']>0:stage_ratio=max(stage_ratio,sum(errs)/cert['full_stage_bound']);stage_max=max(stage_max,errs[0])
            start=time.perf_counter();from atmospheric_plasma_core import ReactiveColumn
            r=ReactiveColumn.step(a,I,t);time_s+=time.perf_counter()-start
            a.trace[-1]['diffusion']=diff;a.trace[-1]['diffusion_certificate']=cert
            W+=a.trace[-1]['source_work'];energy=max(energy,abs(a.total()-init-W));gauss=max(gauss,r['gauss']);assert min(a.pop.ravel())>=0 and min(a.heat)>=-1e-13
            err_full=float(np.linalg.norm(np.concatenate([(getattr(a,k)-v).ravel() for k,v in zip(['pop','D','B','heat','m'],ref_states[t])])));maxerr=max(maxerr,err_full)
            hist.append([cert['skipped'],cert['bound'],errs[0],cert['full_stage_bound'],sum(errs),err_full])
        assert energy<1e-10 and gauss<1e-10
        if budget==0:assert maxerr<1e-10
        row=dict(budget=budget,skipped=sum(c['skipped'] for c in a.certificates),visits=a.diff_visits,refusals=a.refused,stage_population_bound=max(c['bound'] for c in a.certificates),stage_population_error=stage_max,stage_full_bound=max(c['full_stage_bound'] for c in a.certificates),stage_ratio=stage_ratio,full_trajectory_error=maxerr,gauss=gauss,energy=energy,iterations=a.solver.iterations,matvecs=a.solver.matvecs,background_calls=a.solver.transforms,seed_green_columns=len(a.cache.columns),seconds=time_s,dense_seconds=dense_time,full_visits=len(source)*len(G),margin=min(c['margin'] for c in a.certificates));results.append(row);histories[budget]=(np.array(hist),a)
    return results,histories

def main():
    p=argparse.ArgumentParser();p.add_argument('--archive',action='store_true');args=p.parse_args();root=Path(__file__).resolve().parent.parent
    n,m=exact_checks();print('exact pair cases',n,'limiter modulus controls',m)
    rng=np.random.default_rng(369)
    for nx,nz in [(2,3),(4,3)]:
        G,C,_=mesh(nx,nz);run(nx,nz,rng.normal(0,.05,(8,len(G))),0,[0,1e-4,1e-3])
    print('synthetic geometry stage bounds passed')
    if not args.archive:return
    source=np.load(root/'transverse_reduction.npz')['full_source'][:24];rows,h=run(9,12,source,64,[0,1e-6,1e-5,1e-4,1e-3]);print(json.dumps(rows,indent=2));(root/'tail_results.json').write_text(json.dumps(dict(exact=n,limiter=m,rows=rows),indent=2))
    import gzip
    hist,a=h[1e-4]
    with gzip.open(root/'tail_trace.json.gz','wt') as f:json.dump(a.trace,f,separators=(',',':'))
    import matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
    fig,ax=plt.subplots(2,2,figsize=(11,8),layout='constrained');
    im=ax[0,0].imshow(np.log10(np.maximum(a.pop[:,2].reshape(13,10),1e-25)),origin='lower',vmin=-25,vmax=-2);fig.colorbar(im,ax=ax[0,0],label='log10 electron population');ax[0,0].set(title='1. Nonzero tail retained, not deleted',xlabel='Horizontal node',ylabel='Vertical node')
    for i in range(0,10,3):ax[0,0].axvline(i-.5,ls=':',color='white',alpha=.6)
    for i in range(0,13,3):ax[0,0].axhline(i-.5,ls=':',color='white',alpha=.6)
    ax[0,1].plot(np.arange(1,25),hist[:,0],label='Interior edge visits omitted');ax[0,1].axhline(237,ls=':',label='All mesh edges');ax[0,1].set(title='2. Regional admission per diffusion stage',xlabel='Tick',ylabel='Edges');ax[0,1].legend()
    ax[1,0].semilogy(np.maximum(hist[:,1],1e-18),label='Derived population error bound');ax[1,0].semilogy(np.maximum(hist[:,2],1e-18),label='Same-start reference error');ax[1,0].axhline(1e-4,ls=':',label='Stage tolerance');ax[1,0].set(title='3. Every accepted stage meets its budget',xlabel='Tick',ylabel='Population L1 error');ax[1,0].legend()
    ax[1,1].plot([r['budget'] for r in rows[1:]],[100*(1-r['visits']/r['full_visits']) for r in rows[1:]],marker='o');ax[1,1].set_xscale('log');ax[1,1].set(title='4. Work avoided includes failed attempts',xlabel='Stage population tolerance',ylabel='Diffusion edge visits avoided (%)');fig.suptitle('Regional plasma diffusion — normalized model; stage bounds, not full nonlinear bounds');fig.savefig(root/'atmospheric_tail.png',dpi=150)
if __name__=='__main__':main()

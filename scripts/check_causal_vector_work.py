"""Same-object passive/endpoint work regression; manufactured reference only."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix,diags
from scipy.sparse.linalg import splu
from solar_earth_p0_causal_vector import assemble
from solar_earth_p0_integrated_trace import samples


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args()
    obj=json.loads(a.input.read_text());coeff=obj['coeffs'] if isinstance(obj,dict) else obj;table=np.loadtxt(a.profile,delimiter=',',skiprows=1)
    rows=samples(coeff,3,12,24);(S,D,J),n=assemble(rows,table,3,1000.);N=S.shape[0]
    C=diags(1/np.sqrt(S.diagonal()));M=(C@S@C).tocsc();H=(C@D@C).tocsc();Q=(C@J@C).tocsc()
    P=csr_matrix((np.ones(2),([0,2*n],[0,1])),shape=(N,2));P=C@P;B=P.toarray();W=P@P.T
    # Positive-real transfer of the unloaded, finite descriptor system.
    tests=[]
    for s in (1+0j,1+2j,3+5j,10+20j):
        x=splu((s*M+H-Q).tocsc()).solve(B.astype(complex));Z=B.T@x;G=(Z+Z.conj().T)/2
        exact=x.conj().T@((H+s.real*M)@x);err=np.linalg.norm(G-exact)/max(1.,np.linalg.norm(G))
        assert err<1e-9 and np.linalg.eigvalsh(G).min()>-1e-10
        tests.append(dict(s=[s.real,s.imag],relative_identity_error=float(err),min_real_eigenvalue=float(np.linalg.eigvalsh(G).min())))
    # Generic coordinate-only SPD mass change, not a material response law.
    # The same source history, initial zero state and fixed abstract load in both histories.
    # Arbitrary auxiliary coordinate chosen by index, not by resonance or sensitivity.
    L=diags(np.bincount([2*n+1],weights=[.1],minlength=N),format='csc');A=Q-H-W-L
    scale=np.ones(N);scale[-1]=1.1;U=diags(scale);V=(U@M@U).tocsc()
    dt=.001;results=[];maxerr=0.
    for switched in (False,True):
        x=np.zeros(N);ledger={k:0. for k in ('natural','controller','modulation','loss','useful','storage')};cache={}
        for k in range(20):
            i,j=(k%2,(k+1)%2) if switched else (0,0);S0,S1=[(M,V)[t] for t in (i,j)]
            if (i,j) not in cache:cache[i,j]=splu((S1-dt*A/2).tocsc())
            inc=np.array([1.,0.]) if 3<=k<7 else np.zeros(2);fn=2*B@inc
            y=cache[i,j].solve((S0+dt*A/2)@x+dt*fn);mid=(x+y)/2
            reflected=inc-B.T@mid
            q=dict(natural=dt*(inc@inc-reflected@reflected),controller=0.,modulation=-.5*(x@((S1-S0)@y)),loss=dt*(mid@(H@mid)),useful=dt*(mid@(L@mid)),storage=.5*(y@(S1@y)-x@(S0@x)))
            err=abs(q['storage']+q['loss']+q['useful']-q['natural']-q['modulation']);maxerr=max(maxerr,err);assert err<1e-9
            for name in ledger:ledger[name]+=q[name]
            x=y
        assert abs(ledger['storage']-.5*x@(M@x))<1e-9
        assert abs(ledger['storage']+ledger['loss']+ledger['useful']-ledger['natural']-ledger['modulation'])<1e-9
        results.append(dict(switched=switched,**{k:float(v) for k,v in ledger.items()}))
    rec=dict(scope='PASSIVE_CAUSAL_VECTOR_AND_ABSTRACT_ENDPOINT_WORK',states=N,positive_real=tests,histories=results,time_steps=40,max_step_error=float(maxerr),restored_metric=True,restored_state=False,physical_admission=False)
    a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
if __name__=='__main__':main()

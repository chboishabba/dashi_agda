"""Local acceptance for source-supported lossless directions; synthetic only."""
import json
from itertools import combinations
from pathlib import Path
import numpy as np
import sympy as s
from factored_terminal import wave_terminal,witness,factored_terminal
from solar_earth_p0_receiver_geometry import compare,reverse_wave_target


def main():
    rng=np.random.default_rng(369); checks=0; maxerr=0.
    def eq(a,b):
        nonlocal checks,maxerr
        err=float(np.linalg.norm(np.asarray(a)-np.asarray(b))/max(1.,np.linalg.norm(a),np.linalg.norm(b)));maxerr=max(maxerr,err)
        assert err<1e-9,err;checks+=1
    # Actual tetrahedral incidence, mixed electric/magnetic lossless state.
    def inc(high,low):
        return np.array([[sum((-1)**i for i in range(len(h)) if h[:i]+h[i+1:]==l) for l in low] for h in high])
    v=[(i,) for i in range(4)];e=list(combinations(range(4),2));f=list(combinations(range(4),3));G=inc(e,v);C=inc(f,e);D=inc([tuple(range(4))],f)
    eq(C@G,0);eq(D@C,0)
    J=np.block([[np.zeros((6,6)),C.T],[-C,np.zeros((4,4))]])
    H=np.diag([1.]*6+[0.]*4);P=np.vstack((rng.normal(size=(6,2)),np.zeros((4,2))))
    for omega in (.3,1.,2.1,5.):
        A=H-J+P@P.T+1j*omega*np.eye(10)
        for _ in range(24):
            a=rng.normal(size=(2,3))+1j*rng.normal(size=(2,3));F=2*P@a
            # Redundant receiver coordinate retained deliberately.
            B=np.vstack((rng.normal(size=(6,2)),np.zeros((4,2))));B=np.column_stack((B,B[:,0]))
            t=wave_terminal(A,B,H,P,a);assert t['status']=='FACTORED_CONDITIONAL';checks+=1
            eq(t['R'],(t['Z']+t['Z'].conj().T)/2);eq(t['U'],t['T']@np.vstack((np.zeros((10,3)),2*a)))
            eq(t['source_cap'],np.vdot(a,a).real);eq(t['candidate_work'],t['projected_work'])
            assert t['numerical_rank']==2 and not t['rank_certified'];checks+=1
            for target in (0.,.1*t['candidate_work'],.9*t['candidate_work']):
                z=witness(A,B,F,t,target);assert z['status']=='CONDITIONAL_CURRENT_WITNESS';checks+=1;eq(z['work'],target)
            L=np.eye(3)*.3;x=np.linalg.solve(A+B@L@B.T,F);i=L@B.T@x;out=a-P.T@x
            load=np.vdot(i,B.T@x).real;eq(np.vdot(a,a).real-np.vdot(out,out).real,np.vdot(x,H@x).real+load)
            assert load<=t['source_cap']+1e-9 and load<=t['candidate_work']+1e-9;checks+=1
            z=compare(np.eye(10),H,J,P,B,a,omega,L)
            eq(z['load_input'],load);eq(z['ideal_upper'],t['source_cap']);eq(z['ideal_projection_estimate'],t['candidate_work'])
            assert z['ideal_upper_kind']=='SOURCE_CAP_CONDITIONAL';checks+=1
            inv=reverse_wave_target(A,B,H,P,a,.5*t['candidate_work'])
            assert inv['status']=='CONDITIONAL_CURRENT_WITNESS';checks+=1;eq(inv['work'],.5*t['candidate_work'])
    # True lossless terminal with zero source, not a fake regularized mode.
    A=np.diag([1.,1j]);B=np.eye(2);G=np.array([[1.],[0.]]);c=np.array([[2.]])
    t=factored_terminal(A,B,G,c);eq(t['R'],np.diag([1.,0.]));eq(t['U'],[[2.],[0.]]);eq(t['candidate_work'],1.)
    assert factored_terminal(np.diag([1.,0.]),B,G,c)['status']=='REOPEN_OPERATOR';checks+=1
    try: factored_terminal(A,B,np.eye(2),np.ones((2,1)))
    except ValueError: checks+=1
    else: raise AssertionError('active or wrong factor admitted')
    # Source-coordinate square identity, scalar real/imaginary lift.
    a,b,x,y=s.symbols('a b x y',real=True)
    assert s.expand(a*x+b*y-x*x-y*y-((a*a+b*b)/4-(x-a/2)**2-(y-b/2)**2))==0;checks+=1
    # Oriented Poynting sign: E=x, H=y, outward normal=z.
    e,h,n=np.eye(3);out=e@np.cross(h,n);eq(out,1);eq(-out,-1)
    print(json.dumps(dict(scope='SYNTHETIC_FACTORED_TERMINAL_NOT_EARTH_CALIBRATION',checks=checks,max_relative_residual=maxerr,physical_admission=False)))
if __name__=='__main__':main()

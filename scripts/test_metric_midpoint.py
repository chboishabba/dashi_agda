"""Generic finite energy-coordinate audit; no planetary actuator or tuning."""
import json
import numpy as np
import sympy as s
from solar_earth_p0_causal import metric_midpoint,midpoint
from smith_filsinger_floquet_sympy import floquet


def main():
    rng=np.random.default_rng(369);checks=0;worst=0.
    def eq(a,b):
        nonlocal checks,worst
        e=float(np.linalg.norm(np.asarray(a)-np.asarray(b))/max(1.,np.linalg.norm(a),np.linalg.norm(b)));worst=max(worst,e);assert e<1e-9;checks+=1
    # Exact matrix identity includes off-diagonal storage changes.
    for n in (1,2,3,4,5):
        def sym(tag):
            return s.Matrix(n,n,lambda i,j:s.Symbol(f'{tag}{min(i,j)}_{max(i,j)}',real=True))
        S0,S1=sym('a'),sym('b');x=s.Matrix(s.symbols(f'x0:{n}',real=True));y=s.Matrix(s.symbols(f'y0:{n}',real=True))
        assert s.expand((y.T*S1*y-x.T*S0*x-(x+y).T*(S1*y-S0*x)+x.T*(S1-S0)*y)[0])==0;checks+=1
    for n in (2,3,5,8):
        for _ in range(24):
            X,Y,Z,F,J=[rng.normal(size=(n,n)) for i in range(5)];S0=X.T@X+np.eye(n);S1=Y.T@Y+np.eye(n);D=Z.T@Z;L=F.T@F;Q=J-J.T;x,fn,fc=rng.normal(size=(3,n));dt=.13
            a=metric_midpoint(S0,S1,D,Q,L,x,fn,fc,dt);eq(a['residual'],0)
            assert a['loss']>=0 and a['useful']>=0;checks+=1
            b=metric_midpoint(S0,S0,D,Q,L,x,fn,fc,dt);y,w,h=midpoint(S0,D+L,Q,x,fn+fc,dt)
            eq(b['state'],y);eq(b['natural']+b['controller'],w);eq(b['loss']+b['useful'],h);eq(b['modulation'],0)
    # Fixed dimensionless manufactured periodic maps. Existing exact Floquet
    # owner supplies periodic initial state; no search over perturbations.
    rows=[];M0=s.eye(2);M1=s.Matrix([[s.Rational(6,5),s.Rational(1,10)],[s.Rational(1,10),s.Rational(9,10)]]);D=s.eye(2);L=s.diag(s.Rational(1,3),0);Q=s.Matrix([[0,1],[-1,0]]);dt=s.Rational(1,4);F=s.Matrix([1,0]);A=Q-D-L
    for switched in (False,True):
        metrics=[M0,M1 if switched else M0,M0,M1 if switched else M0,M0];maps=[]
        for S0,S1 in zip(metrics[:-1],metrics[1:]):
            C=(S1-dt*A/2).inv();maps.append((C*(S0+dt*A/2),C*dt*F))
        for carrier in (1,-1,s.I):
            for natural in (False,True):
                mon,states=floquet(maps,carrier,s.Matrix([int(natural)]));states=[v.applyfunc(lambda x:s.simplify(s.re(x))) for v in states];assert states[0]==states[-1];checks+=1
                # Same endpoint metric M0=I; contraction is a diagnostic here.
                contraction=float(np.linalg.norm(np.array(mon,float),2));assert contraction<1;checks+=1
                total={k:0. for k in ('natural','controller','modulation','loss','useful','storage')}
                for i,(S0,S1) in enumerate(zip(metrics[:-1],metrics[1:])):
                    ar=metric_midpoint(*[np.array(v,float) for v in (S0,S1,D,Q,L)],np.array(states[i],float).ravel(),np.array(F,float).ravel()*natural*float(s.re(carrier**i)),np.zeros(2),float(dt))
                    eq(ar['state'],np.array(states[i+1],float).ravel());eq(ar['residual'],0)
                    for k in total:total[k]+=ar[k]
                eq(total['storage'],0);eq(total['loss']+total['useful'],total['natural']+total['controller']+total['modulation'])
                if not natural: eq(total['useful'],0)
                rows.append(dict(switched=switched,carrier=str(carrier),natural_present=natural,contraction=contraction,**total))
    print(json.dumps(dict(scope='FINITE_METRIC_WORK_NOT_PHYSICAL_ADMISSION',checks=checks,max_relative_residual=worst,periodic=rows,physical_admission=False)))
if __name__=='__main__':main()

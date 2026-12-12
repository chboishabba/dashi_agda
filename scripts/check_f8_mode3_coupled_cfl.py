"""W12.5 original mode3 unweighted SBP energy and conservative coupled CFL.
Finite matrix diagnostics; continuum proof and actual producer replay separate.
"""
import math
import numpy as np
import sympy as s


def exact():
    v,p,m=s.symbols('v p m',real=True);a=(1+v)/2;c=(1-v)/2
    wall=-a*(1+v)*p*p/2+c*(1-v)*m*m/2+2*c*m*((1+v)*p-(1-v)*m)
    # H0=dy/2, actual penalty 2/dy, hence factor c, not 2c.
    wall=wall-c*m*((1+v)*p-(1-v)*m)
    assert s.expand(wall+((1+v)*p-(1-v)*m)**2/4)==0
    far=a*(1+v)*p*p/2-c*(1-v)*m*m/2-a*(1+v)*p*p
    assert s.expand(far+((1+v)**2*p*p+(1-v)**2*m*m)/4)==0
    # Shifted dissipative RK polynomial certificate: use existing Gram identity.
    Q=s.Matrix(4,4,lambda i,j:s.Symbol('q%d%d'%(min(i,j),max(i,j))))
    p=s.Matrix([1,1,s.Rational(1,2),s.Rational(1,6)])
    G=s.Matrix([[1,s.Rational(1,2),s.Rational(1,6)],[s.Rational(1,2),s.Rational(1,3),s.Rational(1,6)],[s.Rational(1,6),s.Rational(1,6),s.Rational(1,12)]])
    D=s.Matrix(3,3,lambda i,j:-Q[i+1,j]-Q[i,j+1])
    assert s.expand((p.T*Q*p)[0]-Q[0,0]+sum(G[i,j]*D[i,j] for i in range(3) for j in range(3))+Q[2,2]/12-Q[3,3]/36)==0
    H=G[:2,:2];assert H.det()==s.Rational(1,12)
    assert G[2,2]-(G[2,:2]*H.inv()*G[:2,2])[0]==-s.Rational(1,36)
    print('PASS exact unweighted wall/far SBP and shifted RK3 Gram identity',flush=True)


def raw(d,nr,ny,dr,dy,b,v):
    """Active-cell literal mode3 matrix in unweighted energy coordinates."""
    r=np.arange(nr)*dr;hi=(r+dr/2);lo=np.maximum(r-dr/2,0);V=(hi**d-lo**d)/d
    L=np.zeros((nr,nr));cp=hi**(d-1)/(V*dr);cm=lo**(d-1)/(V*dr)
    for j in range(nr):
        L[j,j]=-cp[j]-cm[j]
        if j+1<nr:L[j,j+1]=cp[j]
        if j:L[j,j-1]=cm[j]
    S=-np.sqrt(V)[:,None]*L/np.sqrt(V)[None,:]
    lam,vec=np.linalg.eigh(S);assert lam[0]>0
    Ar=(vec*np.sqrt(lam))@vec.T
    H=np.full(ny,dy);H[[0,-1]]*=.5
    D=np.zeros((ny,ny));D[0,:2]=[-1,1];D[-1,-2:]=[-1,1]
    for j in range(1,ny-1):D[j,j-1]=-.5;D[j,j+1]=.5
    D=np.sqrt(H)[:,None]*D/np.sqrt(H)[None,:]/dy
    assert np.linalg.norm(D,2)<=2/dy
    I=np.eye(nr);J=np.eye(ny);a=(1+v)/2;c=(1-v)/2
    W=np.kron(np.diag(1.5/(b+np.arange(ny)*dy)),I);R=np.kron(J,Ar)
    E0=np.zeros((ny,ny));E0[0,0]=1;EN=np.zeros_like(E0);EN[-1,-1]=1
    E0=np.kron(E0,I);EN=np.kron(EN,I);D=np.kron(D,I)
    Z=np.zeros_like(R)
    M=np.block([[Z,math.sqrt(a)*R,math.sqrt(c)*R],[-math.sqrt(a)*R,2*a*D-W-4*a*EN/dy,math.sqrt(a/c)*W],[-math.sqrt(c)*R,-math.sqrt(c/a)*W+4*math.sqrt(a*c)*E0/dy,-2*c*D+W-4*c*E0/dy]])
    # transformation from fixed unweighted coordinates sqrt(A)U,P,M.
    scale=np.r_[np.ones(nr*ny),np.full(nr*ny,math.sqrt(a)),np.full(nr*ny,math.sqrt(c))]
    # rank-one warp and skew radial are separate from normal+SAT dissipator.
    gamma=1.5/(b*math.sqrt(a*c));K=math.sqrt(4*d)/dr+8/dy+gamma
    assert np.linalg.norm(M,2)<=K*(1+1e-12)
    assert np.linalg.eigvalsh((M+M.T)/2)[-1]<=gamma*(1+1e-12)
    return M,scale,gamma,K


def clock(T):
    # Literal t-dependent geometry only; use t as supplied for frozen probes.
    return 1/T,-1/math.sqrt(1+T*T)


def run():
    exact();count=0;worst=0.;ratios=[]
    for d in (3,7,11):
        for t in (1.,2.,12.):
            for dr,dy in ((.02,.03),(.01,.015)):
                b,v=clock(t);M,scale,gamma,K=raw(d,4,5,dr,dy,b,v);dt=.8/(K+gamma)
                Z=dt*(M-gamma*np.eye(len(M)));assert np.linalg.norm(Z,2)<=1
                R=np.eye(len(Z))+Z+Z@Z/2+Z@Z@Z/6
                gain=np.linalg.norm(R,2);assert gain<=1+2e-12;worst=max(worst,gain)
                # Exact nonautonomous stage ordering (t changes via local T derivative).
                def stage(offset):
                    tt=t+offset*t*t/math.sqrt(1+t*t);bb,vv=clock(tt)
                    mm,ss,_,_=raw(d,4,5,dr,dy,bb,vv)
                    ratio=scale/ss
                    return ratio[:,None]*mm/ratio[None,:]
                I=np.eye(len(M));Q1=I+dt*M;Q2=I+dt*stage(dt);Q3=I+dt*stage(dt/2)
                actual=I/3+2*Q3@(.75*I+.25*Q2@Q1)/3
                frozen=I+dt*M+(dt*M)@ (dt*M)/2+(dt*M)@(dt*M)@(dt*M)/6
                ratios.append(np.linalg.norm(actual-frozen,2)/dt)
                assert np.isfinite(actual).all();count+=1
    print('PASS frozen shifted coupled RK3',count,'max gain',format(worst,'.12g'),'nonautonomous defect/dt max',format(max(ratios),'.8g'),flush=True)
    # Sufficient condition deliberately stricter than historical native dt.
    for dr in (.008,.006):
        dy=.012;gamma=18*math.sqrt(8);k=math.sqrt(44)/dr+8/dy+2*gamma
        assert .0012*k>1
        print('historical dt NOT certified by conservative bound',dr,'sufficient dt',format(1/k,'.8g'),flush=True)

if __name__=='__main__':run()

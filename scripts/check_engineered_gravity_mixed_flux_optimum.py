from check_engineered_gravity_mixed_flux import *
from scipy.linalg import eigh
from scipy.optimize import brentq

def optimize():
    V,W=adjoints();axis=s.Matrix([-y,x,0]); fields=[[ (1-r2)**k*axis for k in (1,2,3)],[curl((1-r2)**(k+1)*axis) for k in (1,2,3)]]
    blocks=[]
    for F in fields:
        diag=[moments(B,V,W) for B in F]; mats=[s.diag(*[d[k] for d in diag]) for k in range(4)]
        for i in range(3):
            for j in range(i+1,3):
                v=moments(F[i]+F[j],V,W)
                for k in range(4):mats[k][i,j]=mats[k][j,i]=s.simplify((v[k]-diag[i][k]-diag[j][k])/2)
        E,M,S,U=mats;blocks.append(tuple(np.array(A,float) for A in (E,M,S+U)))
    # Cross-block moments vanish: toroidal-poloidal cross terms are off-diagonal in azimuthal vs meridional blocks.
    def extrem(l,sign):
        out=[]
        for E,M,Q in blocks:
            ev,V=eigh(sign*Q-l*M,E);v=V[:,-1];out.append((ev[-1],v,v@M@v,v@Q@v))
        return out
    for sign in (1,-1):
        def diff(l):a,b=extrem(l,sign);return a[0]-b[0]
        l=brentq(diff,-10,10,xtol=1e-13);a,b=extrem(l,sign)
        assert a[2]*b[2]<0
        t=-b[2]/(a[2]-b[2]);v=np.sqrt(t)*a[1];w=np.sqrt(1-t)*b[1];E1,M1,Q1=blocks[0];E2,M2,Q2=blocks[1]
        assert abs(v@E1@v+w@E2@w-1)<1e-10 and abs(v@M1@v+w@M2@w)<1e-10
        val=v@Q1@v+w@Q2@w
        assert abs(sign*val-a[0])<1e-10
        print('sign',sign,'dual lambda',l,'dual upper',a[0],'attained',val,'coeffs',v.tolist(),w.tolist(),'residual',v@M1@v+w@M2@w,flush=True)
    print('PASS finite six-mode primal/dual receiver frontier (binary64, not interval certified)')
if __name__=='__main__':optimize()

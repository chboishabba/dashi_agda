"""BR331 joint 6-face four-current and magnetic-harmonic dual-trace packet.
Harmonic port trace is on B and NOT inferred from original RMHD stress.
No physical source->harmonic drive map or exterior is postulated.
"""
import argparse
import numpy as np
import check_hopf369_br321_harmonic_energy_ports as em
from check_hopf369_br329_full_face_packet import manufactured

def run(n):
    g,A,den,local,X=manufactured(n)
    D,h,k,W,E,B=em.setup(n,'manufactured')
    H=em.harmonic(n,D)
    z=np.array([.08,-.05,.03]);B+=np.einsum('a,axyzi->xyzi',z,H)
    Bcurl=B-np.einsum('a,axyzi->xyzi',z,H)
    assert np.max(abs(sum(em.deriv(B[...,i],D,i) for i in range(3))))<1e-12
    dual=[];ordinary=[];dualcurl=[];faces=[]
    for axis in range(3):
        for side,sgn in ((0,-1.),(-1,1.)):
            sl=[slice(None)]*3;sl[axis]=side;sl=tuple(sl)
            tangential=[j for j in range(3) if j!=axis]
            fw=np.multiply.outer(h,h)
            # Actual discrete left null is the transverse harmonic testing
            # function; it is not an authenticated physical detector.
            l=np.linalg.svd(D.T)[2][-1]
            dual_weight=fw*np.multiply.outer(l,l)
            moment=lambda a:sgn*np.sum(dual_weight*a[sl][...,axis])
            dual.append(moment(B));dualcurl.append(moment(Bcurl))
            ordinary.append(sgn*np.sum(fw*B[sl][...,axis]))
            # Keep full 4-current moving conormal for the same oriented face.
            speed=.045*(1+.1*np.tanh(X[sl][...,tangential[0]]))
            xi=np.zeros(A[sl].shape[:-1]);xi[...,0]=-speed;xi[...,axis+1]=sgn
            current=np.einsum('...m,...mn->...n',xi,A[sl])
            assert np.max(abs(current-(sgn*A[sl][...,axis+1,:]-speed[...,None]*A[sl][...,0,:])))<1e-12
            faces.append([np.sum(fw*current[...,nu]) for nu in range(4)])
    R=np.zeros((6,3));O=np.zeros((6,3))
    for a in range(3):
        for axis in range(3):
            for side,sgn in ((0,-1.),(-1,1.)):
                sl=[slice(None)]*3;sl[axis]=side;sl=tuple(sl)
                l=np.linalg.svd(D.T)[2][-1]
                dual_weight=np.multiply.outer(h,h)*np.multiply.outer(l,l)
                R[2*axis+(side==-1),a]=sgn*np.sum(dual_weight*H[a][sl][...,axis])
                O[2*axis+(side==-1),a]=sgn*np.sum(np.multiply.outer(h,h)*H[a][sl][...,axis])
    assert np.linalg.matrix_rank(R,tol=1e-9)==3
    residual=np.array(dual)-np.array(dualcurl)
    recovered=np.linalg.lstsq(R,residual,rcond=None)[0]
    assert np.max(abs(recovered-z))<1e-10
    assert np.max(abs(R@recovered-residual))<1e-10
    if n%2==0:assert np.max(abs(O))<1e-11
    else:assert np.linalg.matrix_rank(O,tol=1e-10)==3
    # Observations from stress A (4-current on each of 6 faces) have no
    # supplied physical map into B-harmonic drive. Both fields are retained.
    stress=np.array(faces)
    assert stress.shape==(6,4)
    assert np.max(abs(stress[:,1:]))>1e-4
    # The background curl is a separately retained face-residual; its
    # projection on harmonic labels can vanish without its source
    # manifestation vanishing. Therefore test all six face rows.
    wrong=np.linalg.lstsq(R,np.array(dual),rcond=None)[0]
    curl_background=np.max(abs(np.array(dualcurl)))
    assert np.max(abs(wrong-z))<1e-10
    if n%2:
        assert curl_background>1e-7
        assert np.max(abs(R@wrong-np.array(dual)))>1e-7
    else:
        assert curl_background<1e-10
    # Face orientations matter, not just the six unoriented magnitudes.
    wrongorient=R.copy();wrongorient[0]*=-1
    assert np.max(abs(wrongorient@z-R@z))>1e-7
    print('BR331',n,'dual rank',np.linalg.matrix_rank(R),'ordinary rank',np.linalg.matrix_rank(O,tol=1e-10),
          'recovered signed modes',recovered.tolist(),'dual reconstruction error',np.max(abs(R@recovered-residual)),
          'curl background',curl_background,'raw trace closure residual',np.max(abs(R@wrong-np.array(dual))),
          'six signed four-current face packets',stress.shape,'max stress momentum',np.max(abs(stress[:,1:])),flush=True)
    print('BR331 HELD authenticated stress->harmonic-source map and causal exterior; full face data retained',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=5);run(p.parse_args().n)

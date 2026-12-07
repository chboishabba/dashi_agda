"""JMD/DASHI symmetric stationary physical-state-to-consumer replay.
Reuse original moment estimator and rank-independent candidate receiver.
Synthetic exact-rational analytic observations, not laboratory data.
"""
from fractions import Fraction as Q
from itertools import product
from check_music_joint_stationary import binom,coeff,emul,epow,estimate,tail,ell
from check_loewner_rank_guard_basis import candidates,intersects


def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,c):return tuple(x*c for x in a)
def upper(a):return sum(map(abs,a))
def round_out(a,bits=96):
    n=1<<bits
    return Q(a[0]*n//1,n),-Q((-a[1])*n//1,n)

def chart(z,m,L=180,bits=400):
    # h(z)=z(1+z^m)^(-2/m); abs binomial coefficients <=1.
    R=upper(z); assert R<1
    u=epow(z,m);p=(Q(1),Q(0));s=(Q(0),Q(0));c=Q(1)
    for k in range(L+1):
        s=add(s,scale(p,c));p=emul(p,u);c*=(-Q(2,m)-k)/(k+1)
    w=emul(z,s);den=1<<bits
    v=tuple(Q(round(x*den),den) for x in w)
    return v,R*(R**m)**(L+1)/(1-R**m)+Q(1,den)

def reading(w,ew,M,m,r,L=8):
    assert upper(w)+ew<=M
    x=scale(w,r);u=epow(x,m);p=x;y=Q(0)
    for k in range(L+1):
        y+=coeff(m,k)*ell(p);p=emul(p,u)
    R=r*M;xi=4*R**m;assert xi<1
    lip=Q(2)/(1-xi)+2*m*xi/(1-xi)**2
    return y,R*tail(Q(1),m,R**m,L)+2*lip*r*ew

def acquire(z,m,noise,budget=4):
    assert 0<=z[1]<z[0] # actual symmetric folded chamber invariant
    M=Q(1,2);w,ew=chart(z,m)
    assert upper(w)+ew<=M
    rs=[Q(k,128) for k in (1,2,3,4)][:budget]
    if len(rs)<4:return 'retain',None,None
    data=[reading(w,ew,M,m,r) for r in rs]
    centers,radii=estimate(m,Q(1),[r*M for r in rs],
                           [y+(-1)**j*noise for j,(y,e) in enumerate(data)],
                           [e+noise for y,e in data])
    obs=[round_out((a-b,a+b)) for a,b in zip(centers,radii)]
    keep=candidates(obs,m,depth=9)
    if not keep:return 'inconsistent',obs,None
    s=(max(Q(0),obs[0][0]),min(Q(1),obs[0][1]))
    b=(min(a for a,_ in keep),max(b for _,b in keep))
    # The true normalized chart enclosure must intersect the output hull.
    true_s=(ell(w)/M-2*ew/M,ell(w)/M+2*ew/M)
    true_b=(w[1]/M-2*ew/M,w[1]/M+2*ew/M)
    assert intersects(s,true_s) and any(intersects(v,true_b) for v in keep)
    # Declared folded-coordinate consumer: each coordinate width <=1/32.
    # A retained box union is an outer set; no guessed point on refusal.
    status='close' if max(s[1]-s[0],b[1]-b[0])<=Q(1,32) else 'retain'
    return status,obs,(s,b)

def main():
    count=0; wide=0
    for m,z in product((3,6,9,12),[(Q(1,4),Q(0)),(Q(5,16),Q(1,16)),(Q(3,8),Q(1,16))]):
        status,_,bounds=acquire(z,m,Q(1,10**110))
        assert status=='close',(m,z,status,bounds)
        count+=1
        status,_,bounds=acquire(z,m,Q(1,10**3))
        assert status=='retain',(m,z,status,bounds)
        wide+=1
    assert acquire((Q(1,4),Q(0)),3,Q(0),budget=3)[0]=='retain'
    print('PASS',count,'end-to-end low-noise folded consumer closures;',wide,'high-noise refusals; one insufficient-budget refusal')
if __name__=='__main__':main()

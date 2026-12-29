"""TG106. Smooth coupled two-rotor diagnostic, not Wilson equilibrium."""
import numpy as np
import sympy as s
from scipy.linalg import eigh
from scipy.special import ive
from matplotlib import pyplot as plt

p,h,m,w=s.symbols('p h m w')
# pi=exp(S)*Z^2, h=Hess S, p=mean Hess log kernel
assert s.expand((h+2*(p+w))-h-2*p-2*w)==0
x=s.symbols('x')
for b in range(1,91):
    assert s.expand(1-x**b-b*x**(b-1)*(1-x)-
                    (1-x)*sum(x**j-x**(b-1) for j in range(b)))==0
# S3 aligned staple moment E sin^2=3 I2/(t I1), include all axes
for t in np.geomspace(1.e-4,600,100):
    q=ive(2,t)/(t*ive(1,t))
    assert min(q,1-3*q)>=1/(4+t)-1.e-12

def run(n,beta):
    a=np.arange(n)*2*np.pi/n
    X=np.stack(np.meshgrid(a,a),-1).reshape(-1,2)
    d=X[:,0]-X[:,1]
    S=beta*(np.cos(d)+.4*np.cos(X).sum(1))
    delta=X[:,None,:]-X[None,:,:]
    K=np.exp(beta*np.cos(delta).sum(2)+(S[:,None]+S[None,:])/2)
    l,U=eigh(K)
    u=abs(U[:,-1])
    pi=u*u
    T=K*u[None,:]/(l[-1]*u[:,None])
    score=-beta*np.sin(delta)
    mean=np.einsum('ij,ijk->ik',T,score)
    v=-np.sin(X)
    gradS=-beta*(np.sin(d)[:,None]*[1,-1]+.4*np.sin(X))
    G=np.cos(X)-v*(gradS+2*mean)
    M=G.T@(pi[:,None]*G)
    centered=(score-mean[:,None,:])*v[:,None,:]
    F=np.einsum('i,ij,ijk,ijl->kl',pi,T,centered,centered)
    H=np.einsum('i,ij,ik->jk',pi*beta*np.cos(d),v*[1,-1],v*[1,-1])
    H+=np.diag(pi@(np.cos(X)**2+beta*v*v*(.4*np.cos(X)+
                        2*np.einsum('ij,ijk->ik',T,np.cos(delta)))))
    C=np.cos(X)-pi@np.cos(X)
    D=np.diag(pi@(v*v))
    assert np.max(abs(M+2*F-H))<2.e-8
    assert np.max(abs(G.T@(pi[:,None]*C)-D))<2.e-8
    V=C.T@(pi[:,None]*C)
    assert min(eigh(V-D@np.linalg.solve(M,D),eigvals_only=True))>-1.e-8
    assert abs(F[0,1])>1.e-6
    bare=np.cos(X)-v*gradS
    lifted=bare[:,None,:]-2*v[:,None,:]*score
    contact=np.einsum('ij,ijk->ik',T,lifted)
    assert np.max(abs(contact.T@(pi[:,None]*contact)-M))<1.e-9
    XC=U.T@(u[:,None]*C)
    Z=U.T@(u[:,None]*G)
    out=[]
    for b in (1,2,4,8,16,32,64):
        loss=V-XC.T@(((l/l[-1])**(2*b))[:,None]*XC)
        floor=b*D@np.linalg.solve(b*M+F,D)
        assert min(eigh(loss-floor,eigvals_only=True))>-1.e-8
        R=Z.T@(((l/l[-1])**(2*b))[:,None]*Z)
        assert min(eigh(F/b-R,eigvals_only=True))>-1.e-8
        out.append(max(eigh(R,M,eigvals_only=True)))
    print(beta,'F12',F[0,1],'return',out[:3])
    return np.array(out)

if __name__=='__main__':
    for beta in (.5,1.,2.):
        r=run(26,beta)
        assert max(abs(r-run(32,beta)))<1.e-8
    # abstract stress test: one coherent block, N-1 ordinary directions
    N=2048
    B=2**np.arange(0,19)
    for label,t in [('coherent',N/2),('transverse',.5)]:
        plt.loglog(B,(t/(1+t))**B,label=label)
        plt.loglog(B,t/B,'--',label=label+' bound')
    plt.ylim(1.e-5,2)
    plt.xlabel('steps b')
    plt.ylabel('squared return')
    plt.title('Abstract rank-one stress test')
    plt.legend()
    plt.savefig('/tmp/ym105.png')

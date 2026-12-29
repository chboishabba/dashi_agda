#!/usr/bin/env python3
"""Full-lattice anchor channel arithmetic and continuous SU2 one-plaquette diagnostic.
Finite-cutoff character truncations, not full lattice nonperturbative proof.
"""
import numpy as np
import sympy as S
from scipy.special import ive
from scipy.linalg import eigh, expm
from itertools import product


def channels():
    Rv, Ra, R6, R62, k = S.symbols('Rv Ra R6 R62 k')
    Rc=(R6+3*R62)/4
    total=(Ra-2*Rv+12*(Rc-Rv))/4 + (Rc-Rv)*k/4
    adj=(Rv-Ra)/8
    six=(Rv-R6)*k/16
    shared=(Rv-R62)*3*k/16
    low=S.expand(total-adj-six-shared)
    assert S.simplify(low-((Ra-2*Rv+12*(Rc-Rv))/4-adj+(Rc-Rv)*k/2))==0
    lim={Rv:S.Rational(1,3),Ra:S.Rational(1,5),R6:S.Rational(2,3),R62:S.Rational(2,7)}
    assert S.simplify(low.subs(lim)-(S.Rational(1,105)+k/42))==0
    assert [v.subs(lim).subs(k,12) for v in [low,adj,six,shared,total]]==[S.Rational(31,105),S.Rational(1,60),-S.Rational(1,4),S.Rational(3,28),S.Rational(71,420)]
    checks=3
    # independent literal face pair counting, actual 5^3 periodic spatial torus
    L=5
    def plus(x,i):return tuple((a+(j==i))%L for j,a in enumerate(x))
    faces=[]
    for x in product(range(L),repeat=3):
        for i,j in ((0,1),(0,2),(1,2)):
            faces.append(frozenset(((x,i),(x,j),(plus(x,i),j),(plus(x,j),i))))
    N=len(faces); pairs=[(i,j) for i in range(N) for j in range(i) if faces[i]&faces[j]]
    assert len(pairs)==6*N;checks+=1
    for i in range(N):
        assert sum(i in p for p in pairs)==12; checks+=1
    for alpha in ([1]*N,[(-1)**i for i in range(N)],[i%7-3 for i in range(N)]):
        norm=sum(a*a for a in alpha);kap=S.Rational(2*sum(alpha[i]*alpha[j] for i,j in pairs),norm)
        # A^2 has coefficient 1/4 on same-plaquette adjoints and 1/2 on distinct pairs;
        # phi^2 has coefficients alpha_i^2/norm and 2 alpha_i alpha_j/norm.
        overlap0=sum(S.Rational(a*a,4*norm) for a in alpha)
        overlap6=sum(S.Rational(alpha[i]*alpha[j],4*norm) for i,j in pairs)
        overlap62=sum(S.Rational(3*alpha[i]*alpha[j],4*norm) for i,j in pairs)
        assert overlap0==S.Rational(1,4);assert overlap6==kap/8;assert overlap62==3*kap/8;checks+=3
        for vals in [(S.Rational(2),S.Rational(1),S.Rational(3),S.Rational(4,3)),(S.Rational(5),S.Rational(2),S.Rational(7),S.Rational(4))]:
            d=dict(zip((Rv,Ra,R6,R62),vals));d[k]=kap
            assert (low+adj+six+shared-total).subs(d)==0;checks+=1
            assert adj.subs(d)==(vals[0]-vals[1])*overlap0/2;checks+=1
            assert six.subs(d)==(vals[0]-vals[2])*overlap6/2;checks+=1
            assert shared.subs(d)==(vals[0]-vals[3])*overlap62/2;checks+=1
    print('PASS',checks,'exact anchor arithmetic and incidence checks')


def eig(beta,s,N):
    # chi_j orthonormal in Haar class measure; cos(theta) multiplication has offdiag 1/2.
    A=(np.eye(N,k=1)+np.eye(N,k=-1))/2
    c=ive(np.arange(1,N+1),beta)/ive(1,beta)
    e=expm((s/2)*(A-np.eye(N)))
    K=(e*c**4)@e
    v,U=eigh(K,subset_by_index=[N-2,N-1]); h=U[:,-1];f=U[:,-2]
    C=f@A@f-h@A@h
    return v[0]/v[1],C


def continuum():
    target=(3-2*np.sqrt(2))**2
    for beta in (1,2,4,8,16,32,64,128):
        N=max(48,int(12*np.sqrt(beta)))
        x=np.array(eig(beta,beta,N));y=np.array(eig(beta,beta,2*N))
        assert np.max(np.abs(x-y))<2e-10
        print(f'beta={beta:3d} N={N:3d} ratio={y[0]:.9f} C={y[1]:+.9f} beta*C={beta*y[1]:+.9f}')
    print('asymptotic target ratio',target,'beta*C',-np.sqrt(2))
    assert abs(y[0]-target)<.002 and abs(beta*y[1]+np.sqrt(2))<.03
    print('PASS 8 nested character truncations and oscillator limit diagnostic')

if __name__=='__main__':
    channels();continuum()

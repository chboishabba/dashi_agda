"""Replay the phase repair and normalization against the committed FM producer.
The original producer is imported, not duplicated. These are pre-W chart
checks, not a marked syntomic decision or filtered periodic comparison.
"""
from math import factorial
from check_monic_fm_bar import PD,Overlap,add,scale,vp
from check_monic_fm_phase_pd import lift_generators


def inv_one_minus(A,z):
    ans=A.one();term=z
    for _ in range(32):
        if not term:return ans
        ans=A.mul(ans,A.clean(add(A.one(),term)));term=A.mul(term,term)
    raise ArithmeticError('inverse did not converge')

def dlog(A,u,ui):
    assert A.mul(u,ui)==A.one()
    R={}
    for i in range(A.n):R=add(R,A.form(A.mul(ui,A.deriv(u,i)),(i,)))
    return A.clean(R)

def log_ratio(A,Z,ui):
    R={}
    for j,c in ((1,1),(2,-2),(3,2),(4,-1)):R=add(R,A.pow(Z,j),c)
    b=A.mul(A.clean(R),A.pow(ui,5));l={}
    for j in range(1,2*(A.N+A.w+3)):
        v=vp(j);k=pow(5,j-1-v,A.mod)*pow(j//5**v,-1,A.mod)
        l=add(l,A.pow(b,j),(-1)**(j+1)*k)
    return A.clean(l)

def log_pd(A,i,unit_inverse):
    L={}
    for j in range(1,A.J):
        L=add(L,A.mul(A.gamma(i,j),A.pow(unit_inverse,j)),(-1)**(j+1)*factorial(j-1))
    return A.clean(L)

def dlog_phase(A,i,g):
    ti=A.mon(A.unitvec(i,g-1));fi=A.gamma(i,1)
    return A.form(A.mul(ti,inv_one_minus(A,A.clean(scale(fi,-1)))),(i,))

def check():
    counts=dict(phase=0,log=0,common_chart=0,mark=0)
    # Genuine original variable/PD coordinates on disclosed signed-unit controls.
    for M,u,eps,v in ((5,2,1,1),(25,7,-1,1),(125,2,1,1),(125,7,-1,2),(125,11,1,5)):
        g=5;O=Overlap((M,M),({(0,0):5},{(0,0):eps*u}),0,1,v,3)
        A=O.chart(g,0);t=2;assert A.J==6
        for w in (1,2):
            for j,F in zip((w,5),lift_generators(w,A.out)):
                out={}
                for q,vec in zip((w,5),F):
                    c={}
                    for a,k in enumerate(vec):c=add(c,A.gamma(t,a),k)
                    out=add(out,A.mul(c,A.gamma(t,q)))
                assert A.clean(A.form(out),A.out)==A.clean(A.phi(A.form(A.gamma(t,j)),w),A.out);counts['phase']+=1
        L=log_pd(A,t,A.one());lf=A.form(L)
        assert A.clean(A.d(lf),A.out)==A.clean(scale(dlog_phase(A,t,g),g),A.out);counts['log']+=1
        assert A.clean(A.phi(lf,1),A.out)==A.clean(lf,A.out);counts['log']+=1
        print("phase/log passed",M,u,eps,v,flush=True)
        if M!=5:continue
        # Mark at coefficient h=5, retained on the larger target filtration.
        S=Overlap((M,M),({(0,0):5},{(0,0):eps*u}),0,1,v,1);S.J=6
        Q=S.primitive_candidate(g,32);assert Q
        R={}
        for (n,side,k),c in Q.items():R=add(R,S.total_column(g,n,side,k),c)
        assert not S.chart(g,0).clean(R,g);counts['mark']+=1
        print("mark passed",M,u,eps,v,flush=True)
        # Common Frobenius-equivariant ambient chart: add t'=U=1-Z.
        # The graph relation is monic of degree 1. No assumption that the
        # chosen U lift commutes with Frobenius is made.
        B=PD((M,M,g,1),({(0,0,0,0):5},{(0,0,0,0):eps*u},{(0,0,0,0):1},
                      {(0,0,0,0):1,(v,1,0,0):-1}),3,J=6,weight=2)
        Z=B.mon((v,1,0,0));U=B.clean(add(B.one(),Z,-1));ui=inv_one_minus(B,Z)
        s=B.var(3);fi=B.gamma(3,1)
        si=B.mul(ui,inv_one_minus(B,B.clean(scale(B.mul(fi,ui),-1))))
        L=log_pd(B,3,ui);lf=B.form(L)
        assert B.clean(B.d(lf),B.out)==B.clean(add(dlog(B,s,si),dlog(B,U,ui),-1),B.out);counts['common_chart']+=1
        expected=B.form(B.clean(scale(log_ratio(B,Z,ui),-1)))
        assert B.clean(add(B.phi(lf,1),lf,-1),B.out)==B.clean(expected,B.out);counts['common_chart']+=1
    print('PASS',sum(counts.values()),counts,'original producer phase/log/common-chart/mark checks')
if __name__=='__main__':check()

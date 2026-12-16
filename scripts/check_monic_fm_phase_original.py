"""Original monic PD replay of centered endpoint and logarithmic derivative.
Imports only the admitted bar producer and the tested packet transport.
No full midpoint/Howell integration or AP199 claim.
"""
from math import prod
from itertools import product
from sympy.functions.combinatorial.numbers import stirling
from check_monic_fm_bar import Overlap, add, scale
from check_monic_fm_phase_transport import encode, decode, shift, phase_derivative_parents


def logbasis(A,t,j):
    R={}
    for n in range(j,A.J):R=add(R,A.gamma(t,n),int(stirling(n,j,kind=1,signed=True)))
    return A.clean(R)


def exp_log(A,t,q):
    # exp(q log(1+f))=(1+f)^q, in the original PD basis.
    R={}
    for j in range(A.J):R=add(R,A.gamma(t,j),prod(q-i for i in range(j)))
    return A.clean(R)


def tpow(A,t,a):
    g=A.m[t];q,b=divmod(a,g)
    return A.mul(A.mon(A.unitvec(t,b)),exp_log(A,t,q))


def spow(A,t,e):
    g=A.m[t];half=pow(2,-1,A.mod)
    return A.mul(tpow(A,t,e*((g+1)//2)),exp_log(A,t,-e*half))


def phase(A,t,a,j):return A.mul(tpow(A,t,a),logbasis(A,t,j))


def form_times(A,P,F):
    R={}
    for (I,e,a),v in F.items():R=add(R,A.form(A.mul(P,{(e,a):v}),I))
    return A.clean(R,A.out)


def wedge(A,F,G):
    R={}
    for (I,e,a),v in F.items():
        for (K,b,c),w in G.items():
            if set(I)&set(K):continue
            J=tuple(sorted(I+K));s=(-1)**sum(i>k for i in I for k in K)
            R=add(R,A.form(A.mul({(e,a):v},{(b,c):w}),J),s)
    return A.clean(R,A.out)


def check():
    counts=dict(endpoint=0,phase=0,product=0,forms=0)
    for M,g,N,v,unit in ((5,5,1,1,1),(125,25,1,1,1),(125,5,3,1,1),(125,5,3,2,-7)):
        O=Overlap((M,M),({(0,0):5},{(0,0):unit}),0,1,v,N)
        A=O.chart(g,1);B=O.chart(g,0);t=2;step=g//5;m=A.out
        Y=A.mul(A.var(t+1),spow(A,t,-1));dlog=A.form(tpow(A,t,-1),(t,))
        dY=A.clean(add(A.form(spow(A,t,-1),(t+1,)),form_times(A,Y,dlog),-pow(2,-1,A.mod)),m)
        assert dY==A.clean(A.d(A.form(Y)),m);counts['product']+=1
        for j,vs in ((0,(1,-4,6,-4,1)),(1,(-1,2,0,-2,1))):
            # Check the whole original endpoint difference, not just one
            # coefficient of the contracted presentation.
            P={};e=2*step
            for q,c in zip(range(-2,3),vs):P=add(P,A.mul(phase(A,t,q*step,j),A.pow(Y,e)),c)
            F=A.form(P);left=O.face(g,1,0).apply(F);right=O.face(g,1,1).apply(F)
            got=B.clean(add(right,left,-1),m)
            raw=tuple(tuple(c if k==j else 0 for k in range(B.J)) for c in vs)
            packet=encode(raw,m);plus=decode(shift(packet,1,m),m);minus=decode(shift(packet,-1,m),m)
            expected={};root=B.mon(tuple(e*x for x in O.Z(B)))
            for q,p,n in zip(range(-2,3),plus,minus):
                for k,(x,z) in enumerate(zip(p,n)):
                    expected=add(expected,B.form(B.mul(root,phase(B,t,q*step,k))),x-z)
            assert got==B.clean(expected,m),(M,g,N,v,j,got,B.clean(expected,m));counts['endpoint']+=1
        for a,j in product((-g//2+1,0,g//2),range(min(A.J,3))):
            F=phase(A,t,a,j);G=A.clean(A.d(A.form(F)),m)
            H={}
            for r in range(A.J-1):
                c=phase_derivative_parents(a,r,g).get(j,0)
                H=add(H,form_times(A,phase(A,t,a,r),dlog),c)
            assert G==A.clean(H,m);counts['phase']+=1
            for e in (1,2):
                F0=A.mul(F,A.pow(Y,e));dF0=A.clean(A.d(A.form(F0)),m)
                H0=add(form_times(A,A.pow(Y,e),G),form_times(A,A.mul(F,A.pow(Y,e-1)),dY),e)
                assert dF0==A.clean(H0,m);counts['product']+=1
                # The original wedge ordering tests the extra sign when a
                # centered root derivative crosses the phase one-form.
                F1=form_times(A,F0,dlog)
                H1=scale(wedge(A,dlog,form_times(A,A.mul(F,A.pow(Y,e-1)),dY)),-e)
                assert A.clean(A.d(F1),m)==A.clean(H1,m);counts['forms']+=1
        print('original chart',M,g,N,v,unit,counts,flush=True)
    print('PASS',sum(counts.values()),counts,'actual original PD column checks')

if __name__=='__main__':check()

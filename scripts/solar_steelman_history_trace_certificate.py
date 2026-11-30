"""Compose actual dense trace, coefficient balls and exact defect replay.
Certifies a rational-time surrogate of the original coefficient law, conditional
on coefficient assembly correctness. Exact 2*pi clock bridge remains separate.
"""
import numpy as np
import sympy as S
from solar_steelman_history_dense_decode import polynomial,q
from bisect import bisect_right
from solar_steelman_history_matrix_enclosure import construct,ratio_operator
from functools import lru_cache
from solar_steelman_history_polynomial_defect import bernstein_bound,defect,logarithmic_norm
from solar_steelman_history_defect_replay import replay

s=S.Symbol('s',real=True)
def restrict(piece,lo,hi):
    a,b,X=piece
    assert a<=lo<hi<=b
    old=next(iter(set().union(*(v.free_symbols for v in X))),s)
    return X.subs(old,(lo-a+(hi-lo)*s)/(b-a),simultaneous=True).applyfunc(S.expand)

class Trace:
    def __init__(self,times,y0,F,d,k):
        self.times=[tuple(map(q,t)) for t in times];self.starts=[t[0] for t in self.times]
        if not self.times or self.starts[0]!=0 or any(b<=a for a,b in self.times) or any(v!=w for (_,v),(w,_) in zip(self.times,self.times[1:])):
            raise ValueError('invalid dense trace coverage')
        if y0.shape!=(len(times),d*k) or F.shape!=(len(times),7,d*k):raise ValueError('invalid dense arrays')
        self.y0,self.F,self.d,self.k=y0,F,d,k
    @lru_cache(maxsize=16)
    def piece(self,j):
        a,b=self.times[j];return a,b,polynomial(self.y0[j],self.F[j],s,self.d,self.k)
    def find(self,lo,hi):
        j=bisect_right(self.starts,lo)-1
        if j<0:raise ValueError('before trace')
        return restrict(self.piece(j),lo,hi)
    def at(self,t):
        j=bisect_right(self.starts,t)-1
        if j<0:raise ValueError('before trace')
        a,b,X=self.piece(j)
        if not a<=t<=b:raise ValueError('outside trace')
        return X.subs(s,(t-a)/(b-a))

def find(pieces,lo,hi):
    if isinstance(pieces,Trace):return pieces.find(lo,hi)
    for p in pieces:
        if p[0]<=lo and hi<=p[1]:return restrict(p,lo,hi)
    raise ValueError('uncovered polynomial interval')

def cuts(pieces,initial,delay,T,phase=()):
    pts={S.Integer(0),T}
    intervals=pieces.times if isinstance(pieces,Trace) else [(a,b) for a,b,_ in pieces]
    for a,b in intervals:
        for t in (a,b):
            for k in range(3):
                z=t+k*delay
                if 0<z<T:pts.add(z)
    for a,b,_ in initial:
        for t in (a,b):
            for k in (1,2):
                z=t+k*delay
                if 0<z<T:pts.add(z)
    for t in phase:
        for k in range(3):
            z=t+k*delay
            if 0<z<T:pts.add(z)
    j=1
    while j*delay<T:
        pts.add(j*delay);j+=1
    return sorted(pts)

def certify(m,a,path,degree=8,block_path=None,prior=(),checkpoint=None,limit=None,metric=None,bank=None):
    with np.load(path,allow_pickle=False) as f:
        d,n,start,stop=map(lambda k:int(f[k]),('d','n','start','stop'))
        delay=q(f['delay']);grid=list(map(q,f['grid']));past=f['past']
        times,y0,F=f['times'],f['y0'],f['F']
    up,down=(1,1) if metric is None else (metric.up,metric.down)
    k=stop-start
    pieces=Trace(times,y0,F,d,k)
    T=pieces.times[-1][1];first_hi=pieces.times[0][1]
    assert grid[0]==-2*delay and grid[-1]==0
    initial=[]
    for j in range(len(grid)-1):
        P=S.Matrix(n,k,[q(v) for v in past[j].ravel()])
        Q=S.Matrix(n,k,[q(v) for v in past[j+1].ravel()])
        initial.append((grid[j],grid[j+1],P+(Q-P)*s))
    @lru_cache(maxsize=8)
    def coeff(lo,hi):return construct(m,a,lo,hi,degree) if bank is None else bank.coeff(lo,hi)
    @lru_cache(maxsize=64)
    def ratio(lo,hi):return ratio_operator(m,a,lo,hi,degree) if bank is None else bank.ratio(lo,hi)
    def hist(lo,hi):
        # The prehistory already is ratio history, so its error has gain 1.
        if hi<=0:return find(initial,lo,hi),S.Integer(0),S.Integer(1)
        assert lo>=0
        X=find(pieces,lo,hi)
        R,er=ratio(lo,hi)
        return R*X,er*bernstein_bound(X,s),down*(bernstein_bound(R,s)+er)
    # Charge exact initial endpoint ratio mismatch rather than trusting
    # the binary64 R(0) used by the integrator.
    R0,er0=ratio(0,first_hi) if bank is None else bank.ratio_at(0)
    X0=pieces.at(0)
    H0=initial[-1][2].subs(s,1)
    basis=S.eye(d+len(initial)*n)[:,start:stop]
    expected=basis[:d,:]
    initial_error=bernstein_bound(R0.subs(s,0)*expected-H0,s)+er0*bernstein_bound(expected,s)
    for j,p in enumerate(initial):
        initial_error=max(initial_error,bernstein_bound(p[2].subs(s,0)-basis[d+j*n:d+(j+1)*n,:],s))
    initial_state_error=up*bernstein_bound(X0-expected,s)
    pts=cuts(pieces,initial,delay,T,() if bank is None else bank.boundaries);pairs=list(zip(pts,pts[1:]))
    slabs=list(prior);prev=None
    assert len(slabs)<=len(pairs)
    for row,pair in zip(slabs,pairs):
        assert len(row)==7 and tuple(row[:2])==pair and min(row[3:])>=0
    if slabs:prev=find(pieces,*pairs[len(slabs)-1]).subs(s,1)
    count=0
    for lo,hi in pairs[len(slabs):]:
        X=find(pieces,lo,hi)
        (A,ea),(B,eb),(C,ec),(R,er)=coeff(lo,hi)
        H1,eh1,r1=hist(lo-delay,hi-delay);H2,eh2,r2=hist(lo-2*delay,hi-2*delay)
        rho=defect(s,hi-lo,X,A,B,C,H1,H2,(ea,eb,ec,eh1,eh2))
        mu=logarithmic_norm(A,s,ea) if metric is None else metric.mu(A,ea)
        gain=lambda M,e:bernstein_bound(M,s)+e if metric is None else metric.input_gain(M,e)
        b=gain(B,eb)*r1;c=gain(C,ec)*r2
        jump=0 if prev is None else up*bernstein_bound(X.subs(s,0)-prev,s)
        slabs.append((lo,hi,mu,b,c,up*rho,jump));prev=X.subs(s,1)
        count+=1
        if checkpoint is not None:checkpoint(slabs)
        if limit is not None and count>=limit and hi<T:return None
    result=replay(delay,T,slabs,initial_state_error,(initial_error,initial_error))
    if block_path is not None:
        with np.load(block_path,allow_pickle=False) as f:
            assert int(f['start'])==start and int(f['stop'])==stop
            assert q(f['delay'])==delay and int(f['knots'])==len(initial)
            stored=S.Matrix([[q(v) for v in row] for row in f['M']])
        assert stored.shape==(d+n*len(initial),k)
        state_read=bernstein_bound(prev-stored[:d,:],s)
        history_read=S.Integer(0);readback=S.Integer(0)
        for j,t in enumerate(grid[:-1]):
            t=T+t
            X=pieces.at(t)
            R,er=ratio(t,t+delay) if bank is None else bank.ratio_at(t)
            Rpoint=R.subs(s,0);H=Rpoint*X
            readback=max(readback,bernstein_bound(Rpoint,s)+er)
            history_read=max(history_read,bernstein_bound(H-stored[d+j*n:d+(j+1)*n,:],s)+er*bernstein_bound(X,s))
        result['state_matrix_error']=down*S.Rational(result['endpoint'])+state_read
        result['history_matrix_error']=readback*down*S.Rational(result['last_window'])+history_read
    result['spacing']=max(v-u for u,v in zip(grid,grid[1:]))
    result['start']=start;result['stop']=stop;result['T']=T;result['delay']=delay
    return result

def fixture():
    p=[(S.Integer(0),S.Integer(1),S.Matrix([[s]])),(S.Integer(1),S.Integer(2),S.Matrix([[1+s]])),(S.Integer(2),S.Rational(5,2),S.Matrix([[2+s/2]]))]
    assert find(p,S.Rational(1,4),S.Rational(1,2))[0]==S.Rational(1,4)+s/4
    assert S.Rational(5,2) in cuts(p,[],S.Integer(1),S.Rational(5,2))
    Z=Trace(np.array([[0.,1.],[1.,2.]]),np.array([[0.],[1.]]),np.zeros((2,7,1)),1,1)
    assert Z.at(1)==S.Matrix([[1]]) and Z.find(0,S.Rational(1,2))==S.zeros(1)
    assert cuts(Z,[],S.Integer(1),S.Integer(2))==[0,1,2]
    print('PASS exact shifted polynomial restriction and lazy trace controls')
if __name__=='__main__':fixture()

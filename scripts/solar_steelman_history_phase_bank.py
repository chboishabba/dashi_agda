"""Reusable canonical phase polynomial balls, shared across trace columns.

Same original additive cell partition. Every piece is locally resumable;
restriction to subintervals preserves the uniform error. No new law.
"""
import sympy as S
from functools import lru_cache
from solar_steelman_history_coefficient_partition import piece,assemble
from solar_steelman_history_harmonic_enclosure import s
from solar_steelman_history_clock import period_bounds

def packet(ops):
    return [dict(rows=P.rows,cols=P.cols,error=str(e),entries=[
        [i,j,[str(x) for x in S.Poly(v,s,domain=S.QQ).all_coeffs()]]
        for (i,j),v in P.todok().items()]) for P,e in ops]

def unpack(z):
    if len(z)!=4:raise ValueError('four operators required')
    out=[]
    for rec in z:
        data={}
        for i,j,cs in rec['entries']:
            if (i,j) in data:raise ValueError('duplicate coefficient entry')
            data[i,j]=S.Poly.from_list(list(map(S.Rational,cs)),s,domain=S.QQ).as_expr()
        e=S.Rational(rec['error'])
        if e<0:raise ValueError('negative error')
        out.append((S.MutableSparseMatrix(rec['rows'],rec['cols'],data),e))
    return tuple(out)

def restrict(ops,a,b,lo,hi):
    if not a<=lo<=hi<=b or a==b:raise ValueError('outside canonical phase slab')
    if lo==a and hi==b:return ops
    t=(lo-a+(hi-lo)*s)/(b-a)
    return tuple((P.applyfunc(lambda v:S.expand(v.subs(s,t,simultaneous=True))),e) for P,e in ops)

class PhaseBank:
    def __init__(self,m,a,delay,T,degree,cache=None,progress=None):
        self.m,self.a=m,a;self.step=S.Rational(delay)
        self.T=max(S.Rational(T),S.Rational(period_bounds()[1]));self.degree=degree
        if self.step<=0:raise ValueError('positive phase step')
        self.count=int(S.ceiling(self.T/self.step))
        self.boundaries=[min(j*self.step,self.T) for j in range(self.count+1)]
        self.cache,self.progress=cache,progress
    def get(self,name,fn):
        return fn() if self.cache is None else self.cache(name,fn)
    @lru_cache(maxsize=4)
    def slab(self,j):
        if not 0<=j<self.count:raise ValueError('phase index')
        lo,hi=self.boundaries[j:j+2]
        def build():
            parts={}
            for k in range(-1,len(self.a['models'])):
                name=f'phase-{j}-cell-{k}'
                z=self.get(name,lambda k=k:packet(piece(self.m,self.a,lo,hi,self.degree,k)))
                parts[k]=unpack(z)
                if self.progress:self.progress(j,k)
            return packet(assemble(parts,len(self.a['models'])))
        return unpack(self.get(f'phase-{j}-assembled',build))
    def index(self,t):
        t=S.Rational(t)
        if not 0<=t<=self.T:raise ValueError('phase outside coverage')
        return min(self.count-1,int(S.floor(t/self.step)))
    def coeff(self,lo,hi):
        lo,hi=map(S.Rational,(lo,hi));j=self.index(lo)
        a,b=self.boundaries[j:j+2]
        return restrict(self.slab(j),a,b,lo,hi)
    def ratio(self,lo,hi):
        lo,hi=map(S.Rational,(lo,hi));j=self.index(lo)
        a,b=self.boundaries[j:j+2]
        return restrict((self.slab(j)[3],),a,b,lo,hi)[0]
    def ratio_at(self,t):
        return self.ratio(t,t)

def fixture():
    P=S.Matrix([[1+2*s,s*s]]);ops=tuple((P,S.Rational(1,10)) for _ in range(4))
    assert unpack(packet(ops))==ops
    sub=restrict(ops,0,2,S.Rational(1,2),1)
    assert sub[0]==(S.Matrix([[S.Rational(3,2)+s/2,(1+s)**2/16]]).applyfunc(S.expand),S.Rational(1,10))
    assert restrict(ops,0,2,1,1)[0]==(S.Matrix([[2,S.Rational(1,4)]]),S.Rational(1,10))
    try:restrict(ops,0,1,0,2)
    except ValueError:pass
    else:raise AssertionError('crossing phase boundary admitted')
    print('PASS exact canonical polynomial restriction and packet controls')
if __name__=='__main__':fixture()

"""Direct mixed coefficient in R[a,b]/(a^2,b^2), using literal wall geometry.
Returns the same symmetric ordered pair as the original polarization.
"""
from itertools import product
from functools import lru_cache
from types import FunctionType
import time
import numpy as np
import check_f8_quadratic_wall_geometry as owner


@lru_cache(None)
def selections(n):
    return tuple(tuple(ids for ids in product(range(4),repeat=n)
                       if sum(ids)==mask and all(not (a&b) for i,a in enumerate(ids) for b in ids[i+1:]))
                 for mask in range(4))


def mul(spec,*xs):
    return np.array([sum(np.einsum(spec,*[x[i] for x,i in zip(xs,ids)]) for ids in group)
                     for group in selections(len(xs))])


def inverse(g):
    a,p,q,r=g;A=np.linalg.inv(a);B=-A@p@A;C=-A@q@A
    return np.array([A,B,C,-A@(p@C+q@B+r@A)])


def power(x,p):
    a,b,c,d=x
    if a.real<=0 or abs(a.imag)>1e-12:raise ValueError('invalid reference normal')
    return np.array([a**p,p*a**(p-1)*b,p*a**(p-1)*c,p*a**(p-1)*d+p*(p-1)*a**(p-2)*b*c])


# The pinned original wall and geom bodies execute unchanged, with only
# coefficient-ring operations rebound in a private namespace.
env=dict(vars(owner),mul=mul,inverse=inverse,power=power)
env['geom']=FunctionType(owner.geom.__code__,env)
wall=FunctionType(owner.wall.__code__,env)


def quadratic(t,P,Q,Pi=None,Pj=None):
    eta=np.diag([-1.,1.,1.,1.,1.]);base=(eta,np.zeros((5,5,5)),np.zeros((5,5,5,5)))
    out=wall(*[np.stack(x) for x in zip(owner.coord(t,0.,base),owner.coord(t,0.,P),owner.coord(t,0.,Q),owner.zerojet())])
    for prefix,dim in (('bulk',5),('intrinsic',4)):
        e=eta[:dim,:dim];p=P[0][:dim,:dim];q=Q[0][:dim,:dim];A=e@p;B=e@q
        E=np.array([np.eye(dim),-A/2,-B/2,3*(A@B+B@A)/8])
        metric=np.array([e,p,q,np.zeros_like(e)])
        np.testing.assert_allclose(mul('ai,ab,bj->ij',E,metric,E),np.array([e,*[np.zeros_like(e)]*3]),atol=1e-10)
        s=owner.fixed_frame(t,dim)
        for name in ('riemann','weyl'):
            R=out[prefix+'_'+name]*np.einsum('a,b,c,d->abcd',s,s,s,s)
            for j in range(4):R=np.moveaxis(mul('ai,abcd->ibcd',E,np.moveaxis(R,j+1,1)),1,j+1)
            out[prefix+'_'+name+'_tetrad']=R
    result={k:v[3]/2 for k,v in out.items()}
    if Pi is not None and Pj is not None:
        G=out['intrinsic_connection'];result['matter_cross']=(owner.connection_stress(G[1],Pj)+owner.connection_stress(G[2],Pi))/2
    return result


def selftest():
    rng=np.random.default_rng(23);rows=[]
    def jet():
        x=[rng.normal(size=(5,)*k)+1j*rng.normal(size=(5,)*k) for k in (2,3,4)]
        x=[(a+a.swapaxes(-1,-2))/2 for a in x];x[2]=(x[2]+x[2].swapaxes(0,1))/2
        return tuple(x)
    for i in range(24):
        P,Q=jet(),jet();Pi,Pj=rng.normal(size=(2,4,4));rows.append((1+i/100,P,Q,Pi,Pj))
    start=time.perf_counter();refs=[owner.quadratic(*r) for r in rows];old=time.perf_counter()-start
    start=time.perf_counter();got=[quadratic(*r) for r in rows];new=time.perf_counter()-start
    worst=0.;count=0
    for a,b in zip(refs,got):
        assert a.keys()==b.keys()
        for k in a:
            np.testing.assert_allclose(a[k],b[k],atol=1e-10,rtol=1e-11,err_msg=k)
            worst=max(worst,float(np.max(abs(a[k]-b[k]))));count+=a[k].size
        np.testing.assert_allclose(b['codazzi'],b['ricci_normal'],atol=1e-10)
        np.testing.assert_allclose(b['gauss_scalar'],b['normal_einstein'],atol=1e-10)
    z=quadratic(1.,owner.zerojet(),owner.zerojet())
    assert all(np.max(abs(x))==0 for x in z.values())
    print('PASS',len(rows),'complex pairs',count,'coefficients max abs defect',worst,'original seconds',old,'direct seconds',new,'ratio',old/new,flush=True)

if __name__=='__main__':selftest()

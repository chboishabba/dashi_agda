"""Exact algebraic endpoint ratio rows, independently checkpointable per cell.
Do not replace the compatible physical endpoint by a rational approximation.
Rational row majorants are certified from outward Fourier store bounds.
"""
import sympy as S
from solar_steelman_history_exact_bounds import ratio_bounds,outward

def row(m,a,k):
    n=len(a['models'])
    if not 0<=k<n:raise ValueError('bad endpoint cell index')
    c=a['models'][k][2]
    z=S.expand(sum(c.values()))
    dz=S.expand(sum(S.I*j*v for j,v in c.items()))
    if not (z.is_positive and dz.is_real):
        raise ValueError('endpoint store positivity or real derivative not proved')
    low,r,rp=ratio_bounds(c)
    if not (low.is_Rational and r.is_Rational and rp.is_Rational and low>0):
        raise ValueError('missing rational Fourier bounds')
    zl=outward(z,'lower');du=outward(abs(dz),'upper')
    if not (zl>=low and r>=(2+2*du)/zl):
        raise ValueError('endpoint ratio majorant not established')
    return dict(cell=k,inv=1/z,slope=dz/z,r=r,rprime=rp,low=low)

def assemble(m,a,rows):
    n=len(a['models'])
    if set(rows)!=set(range(n)):raise ValueError('incomplete endpoint cells')
    nc=m['d']['M'].rows+m['d']['N'].rows+m['H'].rows+32
    d=nc+5*n+4
    R=S.MutableSparseMatrix(n,d,{})
    for k in range(n):
        rec=rows[k]
        if rec['cell']!=k or rec['low']<=0:raise ValueError('mismatched endpoint cell')
        inv,slope=rec['inv'],rec['slope']
        R[k,nc+k]=R[k,nc+n+k]=inv
        R[k,nc+2*n+k]=slope;R[k,nc+3*n+k]=-slope
    return R,max(rec['r'] for rec in rows.values())

def fixture():
    m={'d':{'M':S.eye(1),'N':S.eye(1)},'H':S.eye(1)}
    c={k:S.Integer(0) for k in range(-4,5)};c[0]=3
    a={'models':[(None,None,c)]}
    x=row(m,a,0);R,r=assemble(m,a,{0:x})
    assert R.shape==(1,44) and R[0,35]==S.Rational(1,3)
    assert r>=S.Rational(2,3)
    try:assemble(m,a,{})
    except ValueError:pass
    else:raise AssertionError('incomplete endpoint admitted')
    print('PASS exact algebraic-compatible endpoint row and coverage check')
if __name__=='__main__':fixture()

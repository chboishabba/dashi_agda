"""JMD/DASHI: end-to-end paired history and initial wall controls.
Actual original producer, phase backend and bounded worker; no stubs.
"""
import sympy as S
from check_loewner_chart_admission import reconstruct
from check_loewner_algebraic_phase import chart_factors,boundary_roots,simp,visit
from check_loewner_chart_history import fan_bounds,decide_chart
from check_loewner_global_row_rank import rowset,RAYS,row_from_signs
from check_loewner_supervised import supervised


def main():
    q=S.Rational
    # Original observer branch table, including every sustained wall.
    for a in range(-9,10):
        for b in range(-9,10):
            s=lambda x:(x>0)-(x<0)
            v=row_from_signs(s(a),s(b),s(a-b))
            if v is None:out=(0,0)
            else:
                (u,w),j=v;m=u*a+w*b;out=[(m,0),(0,m),(-m,-m)][j]
            assert out==(max(a,b)-max(b,0),max(a,b)-max(a,0))
    print('PASS 361 original observer branch controls',flush=True)
    D=[(S.I,S.S.One)];x=q(1,4);w=simp(x/(1+x/S.I)**2)
    status,cert=reconstruct(D,w,N=64);assert status=='inside'
    f=chart_factors(D,boundary_roots(D));expected=rowset(visit(D,f,x,RAYS))
    lo,hi=fan_bounds(D,f,w,cert);assert lo==hi==expected
    D=[(S.S.One,S.S.One)];x=(-1+S.I)/2;w=simp(x/(1+x)**2);v=S.conjugate(w)
    r=decide_chart(D,w,v,N=128);assert r==('distinct','rank-two rigidity')
    print('PASS exact initial wall and distinct-state chart rank-two branch',flush=True)
    x=q(1,8)+S.I/32;y=S.conjugate(x)
    for kind in ('chart-history','physical-history'):
        opts={'N':48} if kind=='chart-history' else {}
        r=supervised(kind,D,x,y,seconds=45,**opts);assert r[0]=='equal'
        r=supervised(kind,D,x,y,seconds=.01,**opts);assert r[0]=='unknown'
    print('PASS 4 actual paired-history worker dispatches',flush=True)
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Exact SP9–10 controls; not a Wilson equilibrium or gap test."""
import argparse
from pathlib import Path
import sympy as s

def run():
    checks = 0
    def eq(a, b=0):
        nonlocal checks
        assert s.simplify(a-b) == 0, (a,b)
        checks += 1
    t = s.symbols('t', real=True)
    d, dp, dd, w, wp, ww, R = s.symbols('d dp dd w wp ww R', real=True)
    x = s.cosh(d)-1
    g, h = s.sinh(d)**2, 4*x*x
    eq(h-R*g, x*((4-R)*x-2*R))
    eq(s.diff(g,d,2), 2*(1+4*x+2*x*x))
    eq(s.diff(h,d,2), 8*(3*x+2*x*x))
    q = w+wp*t+ww*t*t/2
    D = d+dp*t+dd*t*t/2
    f = h-R*g
    eq(s.diff(q*f.subs(d,D),t,2).subs(t,0),
       ww*f+2*wp*dp*s.diff(f,d)+w*dd*s.diff(f,d)+w*dp**2*s.diff(f,d,2))
    eq(s.diff(q*f.subs(d,D),t,2).subs({t:0,d:0}),-2*R*w*dp**2)
    # Uniform low-band curvature: exact polynomial certificate.
    y, a = s.symbols('y a', nonnegative=True)
    # x=R*y/32, 0<=y<=1; direct rational mesh plus exact coefficient proof in doc.
    for r in [s.Rational(i,16) for i in range(1,65)]:
        for z in [r*i/256 for i in range(9)]:
            assert 8*(3*z+2*z*z)-2*r*(1+4*z+2*z*z) <= -r
            checks += 1
    # Original three placements on a degenerate block, with moving mark,
    # and arbitrary positive pads. Matrices need not commute.
    A=s.Matrix([[1,2],[2,-1]])
    H=s.Matrix([[3,1],[1,2]])
    Hp=s.Matrix([[1,-2],[3,4]])
    ident=s.eye(2); lam=s.Rational(2,3)
    def jet(m,n):
        return lam**(m+n)*(m*A*H + Hp+n*H*A)
    for u in range(1,5):
        for v in range(1,5):
            for b in range(1,5):
                j0,j1,j2=[jet(u+j*b,v+(2-j)*b) for j in range(3)]
                for entry in (j0-2*j1+j2):
                    eq(entry)
                for entry in ((j0-j2)/2-b*lam**(u+v+2*b)*(H*A-A*H)):
                    eq(entry)
    # Strictly positive, reversible finite transfer; H is a genuine
    # multiplication on its four physical points. Not a Wilson model.
    Q=s.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
    r=s.Rational(1,4)
    K0=Q*s.diag(1,r,r,r)*Q.T
    assert all(x>0 for x in K0); checks+=1
    eq((Q.T*Q-s.eye(4)).norm())
    mark=s.diag(1,-1,1,-1)
    hm=Q.T*mark*Q
    eq((hm-s.Matrix([[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]])).norm())
    # Use the exponential commuting score path. The finite jet of each
    # eigenvalue power is exact, eliminating transcendental expansions.
    lams=[1,r,r,r]; slopes=[0,0,1,-1]
    def p(j,m): return lams[j]**m*(1+m*slopes[j]*t+(m*slopes[j])**2*t*t/2)
    def jet2(expr): return s.series(expr,t,0,3).removeO().expand()
    eps=s.Rational(1,10**8)
    for u,v,b in [(1,1,1),(1,2,1),(2,1,2),(2,3,2)]:
        N=2*(u+v+2*b)
        I=[s.Matrix(4,4,lambda i,k:jet2(p(i,u+j*b)*hm[i,k]*p(k,v+(2-j)*b))) for j in range(3)]
        jz=(I[0]-I[2])/2; jy=I[0]-2*I[1]+I[2]
        m=jet2(sum(z*z for z in jz)); e=jet2(sum(z*z for z in jy))
        Z=sum(p(i,N) for i in range(4))
        num=e+eps*Z; den=m+eps*Z
        r0=num.subs(t,0)/den.subs(t,0)
        assert r0>1; checks+=1
        eq(s.diff(num,t).subs(t,0)); eq(s.diff(den,t).subs(t,0))
        # Newly opened near pair gives E''=0 and M''>0; all far pairs static.
        eq(s.diff(e,t,2).subs(t,0))
        eq(s.diff(m,t,2).subs(t,0),16*b*b*r**(2*(u+v+2*b)))
        eq(s.diff(Z,t,2).subs(t,0),2*N*N*r**N)
        signed=s.diff(num-r0*den,t,2).subs(t,0)
        assert signed<0; checks+=1
        eq(s.diff(num/den,t,2).subs(t,0),signed/den.subs(t,0))
        assert s.diff(num/den,t,2).subs(t,0)<0;checks+=1
    print(f'{checks} exact assertions PASS')

def plot(out):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import numpy as np
    plt.rcParams['svg.fonttype']='none'
    fig, axes=plt.subplots(1,2,figsize=(12.6,5.2))
    fig.patch.set_facecolor('#f8fafc')
    for ax in axes: ax.set_facecolor('#ffffff')
    d=np.linspace(-.55,.55,501); R=.6
    M=np.sinh(d)**2; E=4*(np.cosh(d)-1)**2
    axes[0].plot(d,M,label='Bridge population M',lw=2.6,color='#176b87')
    axes[0].plot(d,E,label='Exchange loss E',lw=2.6,color='#c2410c')
    axes[0].axvline(0,color='#64748b',ls=':');axes[0].set(xlabel='Relative log-transfer difference d',ylabel='Contribution per unit marked weight',title='1 · Opening a coincident pair')
    axes[0].legend(loc='upper center',frameon=False)
    axes[0].annotate('Population grows quadratically;\nloss grows only to fourth order.',xy=(.3,np.sinh(.3)**2),xytext=(-.43,.22),arrowprops={'arrowstyle':'->','color':'#334155'},fontsize=10)
    f=E-R*M
    axes[1].plot(d,f,color='#7e22ce',lw=2.6,label='Signed contribution E − R M')
    cut=np.arccosh(1+R/32)
    axes[1].axvspan(-cut,cut,color='#c4b5fd',alpha=.35,label='Certified negative curvature region')
    axes[1].axhline(0,color='#64748b',ls=':');axes[1].set(xlabel='Relative log-transfer difference d',ylabel='Signed contribution',title='2 · Normalization reverses the inference')
    axes[1].legend(loc='lower center',frameon=False,fontsize=9)
    axes[1].annotate('At coincidence: curvature = −2R',xy=(0,0),xytext=(-.49,-.035),arrowprops={'arrowstyle':'->','color':'#334155'},fontsize=10)
    fig.suptitle('Why opening an energy gap need not increase normalized attenuation',fontsize=17,fontweight='bold',color='#0f172a')
    fig.text(.5,.025,'Exact pair functions; illustration uses R = 0.6. Not a continuum mass-gap proof.',ha='center',fontsize=10,color='#475569')
    fig.tight_layout(rect=[0,.065,1,.91])
    fig.savefig(out, dpi=150)
    fig.savefig(Path(out).with_suffix('.svg'))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--plot',type=Path)
    args=p.parse_args()
    run()
    if args.plot: plot(args.plot)

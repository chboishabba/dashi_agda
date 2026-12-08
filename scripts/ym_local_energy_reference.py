"""Local free-curvature reference only; not interacting Wilson data.
Johl Brown / DASHI, ChatGPT-assisted. Standard Maxwell covariance and Wick.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
import sympy as S


def check():
    u, v, q, t, r = S.symbols('u v q t r', nonnegative=True)
    N = u*v*(u+v)-2*q*(u*u+u*v+v*v)
    assert S.expand(4*N-u*v*(u+v)-2*(u-4*q)*(u*u+u*v+v*v)-u*(v-u)*(v+2*u)) == 0
    K = (t*t+r-2*q)/(t*t+r)**3
    assert S.cancel(-S.diff(K*K,t)-8*t*(t*t+r-2*q)*(t*t+r-3*q)/(t*t+r)**7) == 0
    # Exact rational separated-kernel inequalities, not Monte Carlo.
    lower = 3*F(4,5)**7
    count = 0
    for t0 in map(F,range(2,13)):
        for i in range(11):
            r2=F(i,10)  # support diameter R=1
            for j in range(11):
                q2=r2*F(j,10)
                for s0 in (F(1,10),F(1,2),F(1),F(3)):
                    u0=t0*t0+r2; v0=(t0+s0)**2+r2
                    k=(u0-2*q2)/u0**3; l=(v0-2*q2)/v0**3
                    d=k*k-l*l
                    assert lower*s0/(t0+s0)**9 <= d <= 8*s0/t0**9
                    n=u0*v0*(u0+v0)-2*q2*(u0*u0+u0*v0+v0*v0)
                    assert 4*n>=u0*v0*(u0+v0)
                    count+=2
    print(f'2 symbolic identities; {count} exact rational inequalities PASS')


def visualize(out):
    import numpy as np
    import matplotlib.pyplot as plt
    from matplotlib.patches import Circle, FancyArrowPatch
    plt.rcParams.update({'font.size': 11, 'axes.titlesize': 13})
    fig=plt.figure(figsize=(12,7.6),layout='constrained')
    gs=fig.add_gridspec(2,2,height_ratios=[1,1.25])
    ax=fig.add_subplot(gs[0,:]); ax.set_xlim(-.6,10); ax.set_ylim(-1.3,1.4); ax.axis('off')
    ax.set_title('1  |  Two local energy insertions, separated in Euclidean time',loc='left',weight='bold')
    for x,label in [(1.4,'Left energy smear'),(8.0,'Right energy smear')]:
        ax.add_patch(Circle((x,0),.62,facecolor='none',edgecolor='C0',linewidth=2))
        ax.plot(x,0,'o',color='C0'); ax.text(x,-.85,label,ha='center')
        ax.text(x,.83,'local curvature squared',ha='center',fontsize=10)
    for dy in (-.13,.13):
        ax.add_patch(FancyArrowPatch((2.05,dy),(7.35,dy),arrowstyle='-',linewidth=2,color='C1'))
    ax.text(4.7,.53,'Two free curvature propagators (Wick pairing)',ha='center')
    ax.text(4.7,-.58,'Each propagator decays as $t^{-4}$; their product as $t^{-8}$.',ha='center')
    ax.annotate('',xy=(8,-1.13),xytext=(1.4,-1.13),arrowprops=dict(arrowstyle='<->'))
    ax.text(4.7,-1.08,'time separation $t$',ha='center',va='bottom')
    ax=fig.add_subplot(gs[1,0]); t=np.geomspace(2,100,400); s=1.
    def c(t,r,q): return (t*t+r-2*q)/(t*t+r)**3
    for r,q,label in [(0,0,'Coincident spatial centers'),(1,0,'Transverse offset, R=1'),(1,1,'In-plane offset, R=1')]:
        ax.loglog(t,c(t,r,q)**2-c(t+s,r,q)**2,label=label)
    lo=3*(4/5)**7*s/(t+s)**9; hi=8*s/t**9
    ax.fill_between(t,lo,hi,alpha=.12,label='Proven bound, all offsets R≤1')
    ax.set(xlabel='Time t (reference units)',ylabel='Scaled energy decrement',title='2  |  Local free reference: nonzero power tail')
    ax.grid(True,which='both',alpha=.2); ax.legend(fontsize=8)
    ax=fig.add_subplot(gs[1,1]); t=np.geomspace(2,1000,600)
    ref=t**-8-(t+1)**-8
    # An example exponential envelope, matched at t=2. Not a measured YM curve.
    log_ratio=np.log10(ref[0]/ref)-(t-2)/np.log(10)
    ax.semilogx(t,log_ratio,label='log₁₀(exponential envelope / reference)')
    ax.axhline(0,color='0.4',linewidth=1); ax.set(xlabel='Time t (reference units)',ylabel='Log₁₀ relative allowed remainder',title='3  |  The interaction must cancel the power tail')
    ax.grid(True,which='both',alpha=.2); ax.legend(fontsize=8,loc='lower left')
    ax.text(.04,.92,'Illustrative rate κ=1, not a Yang–Mills estimate.\nThe allowed residual/reference ratio tends to zero.',transform=ax.transAxes,va='top',fontsize=9)
    fig.suptitle('P.408: why local colour-singlet energy requires genuine infrared suppression',weight='bold',fontsize=16)
    fig.savefig(out,dpi=160); plt.close(fig)


if __name__=='__main__':
    check()
    if len(sys.argv)>1: visualize(Path(sys.argv[1]))

"""Illustrate P.55 filter geometry and finite-period error cost, not Wilson data."""
import sys
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt


def main(path):
    W,m,delta=2.,1.,.5
    E=np.linspace(0,3,1401)
    fig,(ax,bx)=plt.subplots(1,2,figsize=(12,5.4),layout='constrained')
    fig.suptitle('Fixed-time-window filters can reveal an arbitrarily small soft spectral band',fontsize=15,weight='bold')
    for n in (2,8,32,128):
        h=W/(2*n); z=2*np.exp(h*(m-E))-1
        vals=np.empty_like(z); soft=z>1
        vals[soft]=np.cosh(n*np.arccosh(z[soft]))
        vals[~soft]=np.cos(n*np.arccos(np.clip(z[~soft],-1,1)))
        ax.semilogy(E,np.maximum(1e-9,np.abs(vals)*np.exp(-W*E/4)),label=f'order {n}')
    ax.axvspan(0,delta,alpha=.12,color='tab:orange',label='target soft band')
    ax.axvline(m,ls='--',color='0.4',label='proposed mass threshold')
    ax.axhline(1,ls=':',color='0.4'); ax.set_ylim(1e-4,1e11)
    ax.set(xlabel='Physical relative energy E',ylabel='Absolute filter amplitude',title='1. Amplify soft energies; hard amplitudes stay ≤ 1')
    ax.legend(loc='upper right',frameon=False,fontsize=9)
    n=np.arange(1,129); h=W/(2*n); q=np.exp(-h*m)
    # The explicit coefficient norm estimate is conservative.
    gain=4*np.sqrt(n*W*(m-delta)/2)/np.log(10)-np.log10(4)
    cost=2*n*np.log10(3+4/q)
    bx.plot(n,gain,label='Guaranteed log₁₀ squared soft gain',lw=2.5)
    bx.plot(n,cost,label='Upper bound on log₁₀ squared coefficient norm',lw=2.5)
    bx.set(xlabel='Filter order n (time support stays fixed)',ylabel='log₁₀ factor',title='2. Finite-period and entry errors must be paid')
    bx.grid(alpha=.2); bx.legend(frameon=False,fontsize=9,loc='upper left')
    fig.text(.5,-.015,'Analytical filter comparison; no measured Yang–Mills spectra. W = 2, m = 1, δ = 0.5.',ha='center',fontsize=10)
    fig.savefig(path,dpi=160,bbox_inches='tight')


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('chebyshev_window.png'))

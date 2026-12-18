"""Illustrative positive spectral response, not interacting Wilson data."""
import sys
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt


def main(path):
    fig, (ax,bx) = plt.subplots(1,2,figsize=(12,5),layout='constrained')
    fig.suptitle('A finite reference controls decay — but does not create a mass gap', fontsize=15, weight='bold')
    E=np.linspace(0,1.5,1000)
    rho=E**7*np.exp(-E)/5040
    ax.plot(E,rho,lw=2.5,label='Gapless density (near zero)')
    ax.fill_between(E,rho,where=E<=1,color='tab:orange',alpha=.5,label='Positive mass below E = 1')
    ax.axvline(1,color='tab:orange',ls='--')
    ax.set(xlabel='Relative energy E (illustrative units)',ylabel='Spectral density',title='1. A colour-singlet quadratic response can be gapless')
    ax.ticklabel_format(axis='y',style='sci',scilimits=(0,0)); ax.legend(frameon=False,fontsize=9,loc='upper left')
    T=np.geomspace(.1,100,400)
    upper=np.exp(-T*np.log1p(1/T))/(T+1)
    gapless=(1+T)**-8-(2+T)**-8
    gapped=(1-np.exp(-1))*np.exp(-T)
    bx.loglog(T,upper,label='Universal upper bound',lw=2.5)
    bx.loglog(T,gapless,label='Gapless quadratic comparator',lw=2.5)
    bx.loglog(T,gapped,label='Single mode with gap E = 1',lw=2,ls='--')
    bx.set(xlabel='Additional physical time T',ylabel='Positive time difference J(T)',title='2. Small response is not the same as exponential decay',ylim=(1e-22,1))
    bx.grid(alpha=.2,which='both');bx.legend(frameon=False,fontsize=9)
    fig.savefig(path,dpi=160)


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('coherent_response_tail.png'))

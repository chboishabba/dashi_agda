import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
x=np.linspace(0,5,501)
F=lambda x:1/np.cosh(x)
fig,ax=plt.subplots(figsize=(9,4.6),layout='constrained')
ax.stackplot(x,1-F(x),F(x)-F(2*x),F(2*x)-F(4*x),F(4*x),labels=['Connected by n','Generated n → 2n','Generated 2n → 4n','Endpoint at 4n'],colors=['#537e9d','#8eaec5','#e3b56f','#5b9e8b'],alpha=.92)
ax.set(xlabel='n × microscopic logarithmic transfer energy of the intensity mode',ylabel='Spectral multiplier (not signed covariance)',ylim=(0,1),xlim=(0,5),title='Exact bridge-scale partition of the integrated score')
ax.legend(loc='center right',framealpha=.94);ax.text(.05,-.25,'The weights sum to one. The underlying signed score–intensity measure need not be positive.',transform=ax.transAxes,fontsize=9)
fig.savefig('/tmp/ym_tg46/scale.svg');fig.savefig('/tmp/ym_tg46/scale.png',dpi=120)

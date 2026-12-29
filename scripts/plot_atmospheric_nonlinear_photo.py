import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

def plot(rows,hist,root):
    fig,ax=plt.subplots(2,2,figsize=(11,8),layout='constrained')
    for r in rows[:4]:
        x=np.arange(1,r['steps']+1);label=('Photon' if r['photo'] else 'No photon')+f", tol={r['budget']:g}"
        ax[0,0].semilogy(x,[max(sum(h['bound']),1e-18) for h in r['history']],label=label)
        if r['photo'] and r['budget']==1e-4:ax[0,0].semilogy(x,[max(sum(h['error']),1e-18) for h in r['history']],'--',label='Measured error, photon 1e-4')
    ax[0,0].set(title='1. Full trajectory bounds (not just diffusion)',xlabel='Tick',ylabel='Mixed state norm');ax[0,0].legend(fontsize=8)
    r=rows[3];labels=['Population L1','Field L2','Heat L1','Radiation L1'];x=np.arange(4);h=r['history'][-1];ax[0,1].bar(x-.17,np.maximum(h['bound'],1e-20),.34,label='Enclosure');ax[0,1].bar(x+.17,np.maximum(h['error'],1e-20),.34,label='Measured');ax[0,1].set_yscale('log');ax[0,1].set_xticks(x,labels,rotation=15);ax[0,1].set(title='2. Last tick: each component independently bounded');ax[0,1].legend()
    ax[1,0].step([r['tick'] for r in hist],[r['nodes'] for r in hist],where='post',label='Photon transport enabled');ax[1,0].step([r['tick'] for r in hist],[r['control'] for r in hist],where='post',label='Photon transport disabled');ax[1,0].set(title='3. Remote seeding without drift or diffusion',xlabel='Tick',ylabel='Nodes with free electrons');ax[1,0].legend()
    im=ax[1,1].imshow(np.log10(np.maximum(np.array(hist[-1]['pop']).reshape(6,6),1e-25)),origin='lower');fig.colorbar(im,ax=ax[1,1],label='log10 electron population');ax[1,1].scatter([2],[2],marker='x',color='white',s=70,label='Original seed');ax[1,1].set(title='4. New neutral-region pairs, not a calibrated streamer',xlabel='Horizontal node',ylabel='Vertical node');ax[1,1].legend()
    fig.suptitle('Reduced plasma–Maxwell stability and delayed photoionization (normalized fixtures)');fig.savefig(root/'atmospheric_nonlinear_photo.png',dpi=150)

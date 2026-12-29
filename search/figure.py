"""Figure 1 of the paper. Run autoencoder_floor.py first; it writes ae_runs.json."""
import json,os,sys,torch,numpy as np
import matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
here=os.environ.get('SCRIPTS') or os.path.dirname(os.path.abspath(__file__))
pre=open(os.path.join(here,'autoencoder_floor.py')).read().split('out=[];t0')[0].replace("return dict(m=m","G.update(y=y,f=f,K=K);return dict(m=m")
G={};exec(pre)
run(1,1,2500,1e-3);prof1=(G['f'],G['y'],G['K']);run(2,2,3000,3e-4);prof2=(G['f'],G['y'],G['K'])
R=json.load(open('ae_runs.json'))
plt.rcParams.update({'font.size':8,'axes.labelsize':8,'xtick.labelsize':7,'ytick.labelsize':7,'legend.fontsize':7,'pdf.fonttype':42,'axes.spines.top':False,'axes.spines.right':False})
fig,ax=plt.subplots(1,2,figsize=(6.3,2.7),layout='constrained')
C={1:'#0072B2',2:'#D55E00'};N={1:'circle',2:'2-sphere'};mk={1:'o',2:'s'}
for m in (1,2):
    P=[r for r in R if r['m']==m];k=np.geomspace(30,1300,60)
    ax[0].plot(k,[floor(m,x) for x in k],color=C[m],lw=1.2);ax[0].plot([r['K'] for r in P],[r['mse'] for r in P],mk[m],color=C[m],ms=3.5,mfc='none',label=N[m])
ax[0].set(xscale='log',yscale='log',xlabel='Lipschitz constant $K$ of the round trip',ylabel='mean squared angular error (rad$^2$)')
ax[0].text(1300,.0021,'minimum, circle',color=C[1],fontsize=7,ha='right',va='top');ax[0].text(1300,7e-5,'minimum, 2-sphere',color=C[2],fontsize=7,ha='right',va='bottom')
ax[0].legend(frameon=False,loc='lower left',title='trained networks',title_fontsize=7)
torch.manual_seed(0)
for m,(f,y,K) in ((1,prof1),(2,prof2)):
    u=torch.linspace(0,4,160);r=u*np.pi/(K+1);hi=[];lo=[]
    for s in r:
        v=torch.randn(400,m+1);v=nrm(v-(v@y)[:,None]*y);z=torch.cos(s)*y+torch.sin(s)*v;e=ang(f(z),z);hi.append(e.max().item());lo.append(e.min().item())
    ax[1].fill_between(u,lo,hi,color=C[m],alpha=.3,lw=0,label=N[m])
ax[1].plot([0,1,4],[np.pi,0,0],'k--',lw=1.2,label='floor')
ax[1].set(xlabel=r'distance from $y$, in units of $\pi/(K+1)$',ylabel='angular error (rad)',ylim=(-.05,3.3),xlim=(0,4));ax[1].legend(frameon=False,loc='upper right')
for a,t in zip(ax,'ab'): a.set_title(t,loc='left',fontweight='bold',fontsize=9)
fig.savefig('floor.pdf');fig.savefig('floor.png',dpi=200)

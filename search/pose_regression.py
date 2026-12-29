"""Pose regression with different rotation codes as targets. Writes pose_runs.json."""
import json,os,time,numpy as np,torch
from scipy.spatial.transform import Rotation as Ro
torch.set_num_threads(1)
here=os.environ.get('SCRIPTS') or os.path.dirname(os.path.abspath(__file__))
orth=lambda F:np.linalg.qr(F.T)[0].T
F5=np.array([[0,0,0,0,0,0,1,0,0],[1,0,0,0,-1,0,0,0,0],[0,1,0,1,0,0,0,0,0],[0,0,0,0,1,-1,0,0,0],[0,0,1,1,-1,0,0,0,0]],float)
CODES={'5, Theorem':orth(F5),'5, optimised':np.loadtxt(os.path.join(here,'output/best5.csv'),delimiter=','),'6, two columns':np.eye(9)[[0,1,3,4,6,7]],'9, full matrix':np.eye(9)}
GEN=np.array([[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]],float)
GRID=Ro.random(4000,random_state=9).as_matrix()
def decode(F,Y,it=25):
    """rotation with the nearest code: Gauss-Newton from the three best grid rotations"""
    GF=GRID.reshape(-1,9)@F.T;d2=(Y**2).sum(1)[:,None]-2*Y@GF.T+(GF**2).sum(1);idx=np.argpartition(d2,3,axis=1)[:,:3];best=None
    for c in range(3):
        R=GRID[idx[:,c]].copy()
        for _ in range(it):
            J=np.einsum('nij,ajk->naik',R,GEN).reshape(len(R),3,9)@F.T;res=Y-R.reshape(-1,9)@F.T
            H=np.einsum('nak,nbk->nab',J,J)+1e-9*np.eye(3);d=np.linalg.solve(H,np.einsum('nak,nk->na',J,res)[...,None])[...,0]
            d*=np.minimum(1,.5/np.maximum(np.linalg.norm(d,axis=1,keepdims=True),1e-12));R=R@Ro.from_rotvec(d).as_matrix()
        c2=((Y-R.reshape(-1,9)@F.T)**2).sum(1)
        if best is None: best,bc=R,c2
        else: m=c2<bc;best[m]=R[m];bc=np.minimum(bc,c2)
    return best
def quat(R): q=Ro.from_matrix(R).as_quat();return q*np.where(q[:,3:]<0,-1,1)
def run(name,seed,noise,steps=6000,n=8,w=128):
    P=np.random.default_rng(0).normal(size=(n,3));P=torch.tensor(P/np.linalg.norm(P,axis=1,keepdims=True),dtype=torch.float32)
    torch.manual_seed(seed);k=4 if name=='4, quaternion' else len(CODES[name])
    net=torch.nn.Sequential(torch.nn.Linear(3*n,w),torch.nn.ReLU(),torch.nn.Linear(w,w),torch.nn.ReLU(),torch.nn.Linear(w,k))
    opt=torch.optim.Adam(net.parameters(),lr=1e-3);sch=torch.optim.lr_scheduler.CosineAnnealingLR(opt,steps)
    POOL=Ro.random(200000,random_state=100+seed).as_matrix()
    T=quat(POOL)*2/3**.5 if k==4 else POOL.reshape(-1,9)@CODES[name].T
    X=torch.tensor(POOL,dtype=torch.float32);T=torch.tensor(T,dtype=torch.float32)
    f=lambda R:torch.einsum('bij,nj->bni',R,P).reshape(len(R),-1)
    for s in range(steps):
        i=torch.randint(0,len(X),(256,));x=f(X[i]);L=((net(x+noise*torch.randn_like(x))-T[i])**2).sum(1).mean()
        opt.zero_grad();L.backward();opt.step();sch.step()
    TE=Ro.random(10000,random_state=7).as_matrix()
    with torch.no_grad(): x=f(torch.tensor(TE,dtype=torch.float32));Y=net(x+noise*torch.randn_like(x)).double().numpy()
    R=Ro.from_quat(Y).as_matrix() if k==4 else decode(CODES[name],Y)
    e=np.degrees(np.linalg.norm(Ro.from_matrix(np.einsum('nji,njk->nik',R,TE)).as_rotvec(),axis=1))
    return dict(code=name,seed=seed,noise=noise,median=np.median(e),p99=np.percentile(e,99),max=e.max())
if __name__=='__main__':
    out=[];t0=time.time()
    for noise in (0.,.1):
        for name in ['4, quaternion',*CODES]:
            for seed in range(5): out.append(run(name,seed,noise));json.dump(out,open('pose_runs.json','w'))
            q=[r for r in out if r['code']==name and r['noise']==noise]
            print(noise,name,'median %.2f  p99 %.2f  max %.1f (means over seeds); max range %.1f-%.1f'%(*[np.mean([r[k] for r in q]) for k in ('median','p99','max')],min(r['max'] for r in q),max(r['max'] for r in q)),'%.0fs'%(time.time()-t0),flush=True)

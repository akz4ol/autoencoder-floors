
import torch,numpy as np,json,time
from scipy.integrate import quad
torch.set_num_threads(2); torch.set_default_dtype(torch.float64)
nrm=lambda x:torch.nn.functional.normalize(x,dim=-1)
def mlp(a,b,w): 
    return torch.nn.Sequential(torch.nn.Linear(a,w),torch.nn.Tanh(),torch.nn.Linear(w,w),torch.nn.Tanh(),torch.nn.Linear(w,b))
def ang(u,v): return 2*torch.atan2((u-v).norm(dim=-1),(u+v).norm(dim=-1))
def sphere_grid(n):
    i=torch.arange(n)+.5;z=1-2*i/n;p=np.pi*(1+5**.5)*i;r=(1-z*z).sqrt();return torch.stack([r*torch.cos(p),r*torch.sin(p),z],1)
def floor(m,K):
    r=np.pi/(K+1);g=lambda t:(np.pi-(K+1)*t)**2*np.sin(t)**(m-1)
    return quad(g,0,r)[0]/quad(lambda t:np.sin(t)**(m-1),0,np.pi)[0]
def run(m,seed,steps,wd,w=48):
    torch.manual_seed(seed);E=mlp(m+1,m,w);D=mlp(m,m+1,w);P=[*E.parameters(),*D.parameters()]
    f=lambda x:nrm(D(E(x)))
    opt=torch.optim.Adam(P,lr=3e-3);sch=torch.optim.lr_scheduler.CosineAnnealingLR(opt,steps)
    for s in range(steps):
        x=nrm(torch.randn(256,m+1));y=f(x);L=((y-x)**2).sum(1).mean()+wd*sum((p**2).sum() for p in P)
        opt.zero_grad();L.backward();opt.step();sch.step()
    for p in P: p.requires_grad_(False)
    if m==1: t=torch.linspace(0,2*np.pi,40001)[:-1];X=torch.stack([t.cos(),t.sin()],1)
    else: X=sphere_grid(40000)
    def K_at(X):
        X=X.clone().requires_grad_(True);Y=f(X);J=torch.stack([torch.autograd.grad(Y[:,i].sum(),X,retain_graph=True)[0] for i in range(m+1)],1)
        return torch.linalg.matrix_norm((J@(torch.eye(m+1)-X[:,:,None]*X[:,None,:])).detach(),2)
    k=K_at(X);top=X[k.topk(20).indices];K=k.max().item();r=1e-2 if m==2 else 2e-4
    for _ in range(12):
        c=nrm(top.repeat(200,1)+r*torch.randn(4000,m+1));kk=K_at(c);K=max(K,kk.max().item());top=c[kk.topk(20).indices];r/=1.7
    e=ang(f(X),X);c=X[e.topk(40).indices];r=2e-2 if m==2 else 3e-4      # locate y with f(y)=-y
    for _ in range(60):
        q=nrm(torch.cat([c,(c.repeat(100,1)+r*torch.randn(4000,m+1))]));d=(f(q)+q).norm(dim=1);c=q[d.topk(40,largest=False).indices];r/=1.35
    y=c[0];res=(f(y[None])+y).norm().item()
    rad=np.pi/(K+1);T=nrm(y+torch.randn(200000,m+1)*rad*torch.rand(200000,1));T=torch.cat([T,X])
    slack=(ang(f(T),T)-(np.pi-(K+1)*ang(T,y[None]))).min().item()
    return dict(m=m,seed=seed,wd=wd,K=K,mse=(e**2).mean().item(),floor=floor(m,K),antipode_residual=res,min_slack=slack)
out=[];t0=time.time()
for m,steps in ((1,2500),(2,3000)):
    for wd in (3e-3,1e-3,3e-4,3e-5,0.):
        for seed in range(3):
            r=run(m,seed,steps,wd);out.append(r)
            print(m,wd,seed,'K %.1f mse %.4f floor %.5f ratio %.1f | residual %.1e min slack %.1e'%(r['K'],r['mse'],r['floor'],r['mse']/r['floor'],r['antipode_residual'],r['min_slack']),'%.0fs'%(time.time()-t0),flush=True)
            json.dump(out,open('ae_runs.json','w'))


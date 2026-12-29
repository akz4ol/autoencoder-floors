
import numpy as np
rng=np.random.default_rng(0)
def ang(u,v): return 2*np.arctan2(np.linalg.norm(u-v,axis=-1),np.linalg.norm(u+v,axis=-1))
def f(x,K):   # pole y*=e_last; cap radius r=pi/(K+1) reflected outwards: t -> pi-K t
    r=np.pi/(K+1); t=ang(x,np.eye(x.shape[1])[-1][None])
    h=x[:,:-1]; h=h/np.maximum(np.linalg.norm(h,axis=1,keepdims=True),1e-300)
    s=np.where(t<r,np.pi-K*t,t)
    return np.concatenate([np.sin(s)[:,None]*h,np.cos(s)[:,None]],1)
def pts(n,m,cap=None):
    x=rng.normal(size=(n,m+1)); return x/np.linalg.norm(x,axis=1,keepdims=True)
for m in (1,2,3,5):
  for K in (1,2,5,20):
    pole=np.eye(m+1)[-1]; best=0
    # random pairs: global, near pole, very close
    A=[pts(200000,m)]; 
    x=pole+rng.normal(size=(200000,m+1))*2/(K+1); A.append(x/np.linalg.norm(x,axis=1,keepdims=True))
    x=np.concatenate(A)
    for sc in (1,.1,1e-3):
        y=x+sc*rng.normal(size=x.shape); y/=np.linalg.norm(y,axis=1,keepdims=True)
        best=max(best,(ang(f(x,K),f(y,K))/ang(x,y)).max())
    e=ang(f(x,K),x); env=np.maximum(0,np.pi-(K+1)*ang(x,pole[None]))
    print(m,K,'max Lipschitz ratio %.6f'%best,'max|err-envelope| %.2e'%np.abs(e-env).max())


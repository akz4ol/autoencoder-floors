
import numpy as np,time,pickle
from scipy.optimize import least_squares
rng=np.random.default_rng(3)
def M_of(x):
    a,c,b,d=x.reshape(4,3); return np.outer(a,b)+np.outer(c,d)
def samp(N):
    def fr():
        a=rng.normal(size=(N,3));a/=np.linalg.norm(a,axis=1,keepdims=True)
        c=rng.normal(size=(N,3));c-=(a*c).sum(1,keepdims=True)*a;c/=np.linalg.norm(c,axis=1,keepdims=True);return a,c
    a,c=fr();b,d=fr();return np.concatenate([a,c,b,d],1)
def resid(F):
    def f(x):
        a,c,b,d=x.reshape(4,3)
        return np.r_[F@M_of(x).ravel(),a@a-1,c@c-1,a@c,b@b-1,d@d-1,b@d,0,0]
    return f
def has_sol(F,X,V,tries):
    q=((V@F.T)**2).sum(1)
    for i in np.argsort(q)[:tries]:
        r=least_squares(resid(F),X[i],method='lm',xtol=1e-14,ftol=1e-14)
        if r.cost<1e-18: return True
    return False
X=samp(20000);V=np.einsum('ni,nj->nij',X[:,:3],X[:,6:9])+np.einsum('ni,nj->nij',X[:,3:6],X[:,9:]);V=V.reshape(len(V),9)
hits=[];t0=time.time();N=0
while time.time()-t0<420 and len(hits)<40:
    nz=rng.integers(6,12);F=np.zeros((5,9));idx=rng.choice(45,nz,replace=False);F.flat[idx]=rng.choice([-1,1],nz);N+=1
    if np.linalg.matrix_rank(F)<5 : continue
    if has_sol(F,X,V,12): continue
    X2=samp(3000);V2=(np.einsum('ni,nj->nij',X2[:,:3],X2[:,6:9])+np.einsum('ni,nj->nij',X2[:,3:6],X2[:,9:])).reshape(-1,9)
    if has_sol(F,X2,V2,150): continue
    hits.append((nz,F)); print(nz,'\n',F.astype(int),flush=True)
print(N,'tried',len(hits),'hits'); pickle.dump(hits,open('so3_hits.pkl','wb'))



import numpy as np,time,json
from scipy.optimize import minimize,least_squares
from scipy.spatial.transform import Rotation as Ro
rng=np.random.default_rng(2026)
def D_of(x):
    def fr(p,q):
        a=np.array([np.cos(p)*np.cos(q),np.sin(p)*np.cos(q),np.sin(q)]);e=np.array([-np.sin(p),np.cos(p),0]);return a,e,np.cross(a,e)
    a,e,g=fr(x[0],x[1]);c=np.cos(x[2])*e+np.sin(x[2])*g
    b,e,g=fr(x[3],x[4]);d=np.cos(x[5])*e+np.sin(x[5])*g
    return (np.outer(a,b)+np.outer(c,d)).ravel()/2**.5
ANG=rng.uniform(0,2*np.pi,(20000,6));POOL=np.array([D_of(x) for x in ANG])
def margin(F,starts,stop=None):
    q=((POOL@F.T)**2).sum(1);b=9.
    for i in np.argsort(q)[:starts]:
        r=least_squares(lambda x:np.r_[F@D_of(x),0],ANG[i],method='lm') if stop else minimize(lambda x:((F@D_of(x))**2).sum(),ANG[i],method='BFGS',options=dict(gtol=1e-11))
        b=min(b,2*r.cost if stop else r.fun)
        if stop and b<stop: return b**.5
    return b**.5
F5=np.array([[0,0,0,0,0,0,1,0,0],[1,0,0,0,-1,0,0,0,0],[0,1,0,1,0,0,0,0,0],[0,0,0,0,1,-1,0,0,0],[0,0,1,1,-1,0,0,0,0]],float)
on=lambda F:np.linalg.qr(F.T)[0].T
six=np.eye(9)[[0,1,3,4,6,7]]
B=np.loadtxt(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'output/best5.csv'),delimiter=',')
# small-integer version of the best map: reduced row echelon form, scaled and rounded
import itertools
print('margins: simple',round(margin(on(F5),400),4),'best',round(margin(on(B),400),4),'6D',round(margin(six,100),4))
for s in (4,5,6,8,10):
    R=np.rint(B*s*1.0);print('rounded x',s,round(margin(on(R),150),4));
    if s==5: R5=R
print('integer map (x5):',R5.astype(int).tolist())
def decode(F,Y,R0,it=25):   # Gauss-Newton on SO(3), vectorised, from the best of a rotation grid
    G=Ro.random(4000,random_state=9).as_matrix();GF=G.reshape(-1,9)@F.T
    idx=np.argsort(((Y[:,None]-GF[None])**2).sum(-1),1)[:,:3];best=None
    for c in range(3):
        R=G[idx[:,c]].copy()
        E=np.array([[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]],float)
        for _ in range(it):
            J=np.einsum('nij,ajk->naik',R,E).reshape(len(R),3,9)@F.T;res=Y-R.reshape(-1,9)@F.T
            H=np.einsum('nak,nbk->nab',J,J)+1e-9*np.eye(3);d=np.linalg.solve(H,np.einsum('nak,nk->na',J,res)[...,None])[...,0]
            nn=np.linalg.norm(d,axis=1,keepdims=True);d*=np.minimum(1,.5/np.maximum(nn,1e-12));R=R@Ro.from_rotvec(d).as_matrix()
        c2=((Y-R.reshape(-1,9)@F.T)**2).sum(1)
        if best is None: best,bc=R,c2
        else: m=c2<bc;best[m]=R[m];bc=np.minimum(bc,c2)
    return best
T=Ro.random(3000,random_state=4).as_matrix();tab={}
for name,F in (('simple5',on(F5)),('best5',on(B)),('6D',six)):
    for sg in (0.,.01,.03):
        Y=T.reshape(-1,9)@F.T+sg*rng.normal(size=(len(T),len(F)));R=decode(F,Y,None)
        e=np.degrees(np.linalg.norm(Ro.from_matrix(np.einsum('nji,njk->nik',R,T)).as_rotvec(),axis=1));tab[name+str(sg)]=[np.median(e),np.percentile(e,99),e.max()]
        print(name,sg,'median %.3f  99%% %.3f  max %.3f deg'%tuple(tab[name+str(sg)]),flush=True)
t0=time.time();N=0;ok=0
while time.time()-t0<900 and N<3000:
    F=on(rng.normal(size=(5,9)));N+=1
    if margin(F,60,1e-16)>1e-7: ok+=1
print('random Gaussian maps:',ok,'of',N,'injective')
json.dump(dict(tab=tab,ok=ok,N=N,int5=R5.tolist()),open('rotation_runs.json','w'))


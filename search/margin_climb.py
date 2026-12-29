"""Hill climb for the margin of a five-feature linear code for SO(3). Writes best5.csv."""
import time
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(5)
F5 = np.array([[0,0,0,0,0,0,1,0,0],[1,0,0,0,-1,0,0,0,0],[0,1,0,1,0,0,0,0,0],[0,0,0,0,1,-1,0,0,0],[0,0,1,1,-1,0,0,0,0]], float)
orth = lambda F: np.linalg.qr(F.T)[0].T
def D_of(x):
    """matrix with singular values (1,1,0)/sqrt(2), flattened, from six angles"""
    def fr(p, q):
        a = np.array([np.cos(p)*np.cos(q), np.sin(p)*np.cos(q), np.sin(q)]); e = np.array([-np.sin(p), np.cos(p), 0])
        return a, e, np.cross(a, e)
    a, e, g = fr(x[0], x[1]); c = np.cos(x[2])*e + np.sin(x[2])*g
    b, e, g = fr(x[3], x[4]); d = np.cos(x[5])*e + np.sin(x[5])*g
    return (np.outer(a, b) + np.outer(c, d)).ravel()/2**.5
def margin(F, starts):
    f = lambda x: ((F@D_of(x))**2).sum()
    return min(minimize(f, rng.normal(size=6), method='BFGS', options=dict(gtol=1e-10)).fun for _ in range(starts))**.5
A = orth(F5); cur = margin(A, 100); t0 = time.time()
while time.time() - t0 < 700:
    B = orth(A + .03*rng.normal(size=A.shape)*rng.choice([.1, .3, 1]))
    if margin(B, 12) <= cur: continue
    m = margin(B, 80)
    if m > cur: A, cur = B, m
print('margin', cur, 'recheck', margin(A, 1500)); np.savetxt('best5.csv', A, delimiter=',')

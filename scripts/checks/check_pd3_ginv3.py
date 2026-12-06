import numpy as np
rng=np.random.default_rng(7)
n=3
worst=0.0
for trial in range(20):
    H0=rng.normal(size=(n,n)); A=rng.normal(size=(n,n))
    # make symmetric-ish like a metric
    H0=(H0+H0.T)/2 + 2*np.eye(n); A=(A+A.T)/2
    if abs(np.linalg.det(H0))<1e-3: continue
    ginv=np.linalg.inv(H0)
    # exact derivative of y -> (H0 + t A)^-1 at t=0 is -ginv A ginv
    exact=-ginv@A@ginv
    # formula: - sum_{j,k} ginv[i,k] * A[k,j] * ginv[j,b]
    form=-np.einsum('ik,kj,jb->ib',ginv,A,ginv)
    # central difference of the whole matrix
    t=1e-6
    fd=(np.linalg.inv(H0+t*A)-np.linalg.inv(H0-t*A))/(2*t)
    worst=max(worst,np.max(np.abs(exact-form)),np.max(np.abs(fd-exact)))
print("max deviation (formula vs exact and vs finite difference):",worst)
assert worst<1e-6

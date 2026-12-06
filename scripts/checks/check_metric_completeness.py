import numpy as np
rng=np.random.default_rng(5)
N=4
L=np.diag([-1.,1.,1.,1.])
P=rng.normal(size=(N,N)); P=(P+P.T)/2
g=L+0.3*P
def ip(u,v): return float(u@g@v)
# start from spacelike coordinate directions e_1,e_2,e_3 and g-orthogonalise
cols=[]
for k in range(1,4):
    v=np.zeros(N); v[k]=1.0
    for c in cols: v=v-ip(v,c)*c
    assert ip(v,v)>0
    v=v/np.sqrt(ip(v,v)); cols.append(v)
E=np.column_stack(cols)
n=np.zeros(N); n[0]=1.0
for c in cols: n=n-ip(n,c)*c
if ip(n,n)>0: n=-n
n=n/np.sqrt(abs(ip(n,n)))
print("g(n,n)=",round(ip(n,n),12)," |g(e_a,e_b)-I|=",np.max(np.abs(np.einsum('ia,ij,jb->ab',E,g,E)-np.eye(3))))
h=np.einsum('ia,ij,jb->ab',E,g,E); hi=np.linalg.inv(h); gi=np.linalg.inv(g)
cand=np.einsum('ia,ab,jb->ij',E,hi,E)-np.outer(n,n)
print("max|ginv - (E h^-1 E^T - n n^T)| =",np.max(np.abs(gi-cand)),"  scale",np.max(np.abs(gi)))
# also: with a non-orthonormal frame (sheared E)
S=rng.normal(size=(3,3)); S=np.eye(3)+0.5*S
E2=E@S
h2=np.einsum('ia,ij,jb->ab',E2,g,E2); hi2=np.linalg.inv(h2)
cand2=np.einsum('ia,ab,jb->ij',E2,hi2,E2)-np.outer(n,n)
print("sheared frame: max|ginv - (E h^-1 E^T - n n^T)| =",np.max(np.abs(gi-cand2)))

"""Direct real polynomial multiplication vs the representation formula, labels 0 and 1."""
from pathlib import Path
import math,itertools as it,json
import numpy as np
import cupy as cp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from spin392 import boxes
out=Path(__file__).parent
def scalar(m):
    # Quaternion left multiplication matrices via the multiplication table.
    q=np.zeros((4,4,4))
    q[0]=np.eye(4)
    for i in [1,2,3]:
        q[i,i,0]=1;q[i,0,i]=-1
        j=i%3+1;k=j%3+1
        q[i,k,j]=1;q[i,j,k]=-1
    t=np.zeros((4,)*m)
    for indices in np.ndindex(t.shape):
        a=np.eye(4)
        for i in indices:a=a@q[i]
        t[indices]=a[0,0]
    return cp.asarray(t)
def basis():
    # Normalized constants, linear harmonics 2x_i and traceless quadratics.
    Q=[]
    for j in range(1,4):
        for i in range(j):
            t=np.zeros((4,4))
            t[i,j]=t[j,i]=1/math.sqrt(2)
            Q.append(t)
        Q.append(np.diag([1]*j+[-j]+[0]*(3-j))/math.sqrt(j*(j+1)))
    d=cp.eye(4)/2
    return {(0,1):d[:,:,None],(1,-1):d[:,None,:],
            (1,1):cp.asarray(np.stack(Q,axis=1))/math.sqrt(3)}
def test(n,M,rng):
    m=len(n);D=4**sum(n)
    t=scalar(m)
    gram=cp.zeros((D,D))
    steps=[(s,1) for s in it.product(*[[-1,1] if i else [1] for i in n])]
    coeff=rng.standard_normal(len(steps))
    for (s,_),z in zip(steps,coeff):
        A=t
        for a,b in zip(n,s):A=cp.tensordot(A,M[a,b],axes=(0,0))
        A=A.transpose(list(range(0,2*m,2))+list(range(1,2*m,2))).reshape(-1,D)
        gram+=z*(A.T@A)
    actual=cp.linalg.eigvalsh(gram).get()
    den,cols=boxes(n,steps)
    ex=[sorted({abs(i-j),i+j}) for i,j in zip(n,n[-1:]+n[:-1])]
    sizes=[math.prod(1+x for x in c) for c in it.product(*ex)]
    prediction=np.sort(np.repeat((np.array(cols).T/den)@coeff,sizes))
    return actual,prediction
rng=np.random.default_rng(20261221)
gpu=cp.cuda.runtime.getDeviceProperties(0)['name'].decode()
M=basis();rows=[]
for m in range(1,5):
    for n in it.product([0,1],repeat=m):
        x,y=test(n,M,rng)
        rows.append(dict(labels=n,dimension=len(x),error=float(np.max(abs(x-y)))))
err=max(q['error'] for q in rows)
print(gpu,len(rows),sum(q['dimension'] for q in rows),err)
assert err<2e-12
(out/'audit393.json').write_text(json.dumps(dict(gpu=gpu,tests=rows),indent=2))
fig,axs=plt.subplots(1,2,figsize=(11.4,4.6),layout='constrained')
fig.suptitle('SU(2) square   /   independent polynomial check',weight='bold',size=15)
a,b=axs
a.plot(np.arange(1,257),x,color='#163969',lw=2.8,label='Direct quaternion calculation')
a.scatter(np.arange(1,257)[::4],y[::4],s=12,color='#e77a33',label='Representation formula',zorder=3)
a.set_title('Four active links, all labels one',loc='left')
a.set_xlabel('Ordered eigenvalue index')
a.set_ylabel('Eigenvalue of a weighted sum of Gram matrices')
a.legend(frameon=False,loc='upper left',fontsize=9)
b.bar(np.arange(1,len(rows)+1),np.array([q['error'] for q in rows])*1e15,color=['#225885' if len(q['labels'])==4 else '#12a195' for q in rows])
b.set_xlabel('Input case, grouped by number of free links')
b.set_ylabel('Maximum absolute error   ×   $10^{-15}$')
b.set_title('All binary input labels, 1 to 4 links',loc='left')
for ax in axs:
    ax.spines[['top','right']].set_visible(False)
    ax.grid(which='major',axis='y',alpha=.18)
fig.savefig(out/'audit393.png',dpi=150)

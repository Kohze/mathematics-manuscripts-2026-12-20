"""Numerical checks of the matched-plane identities. Run with CuPy, numpy and matplotlib."""
from pathlib import Path
import json
import cupy as cp
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
root=Path(__file__).parent

def inverse(x):
    y=x.copy()
    h=1
    while h<y.size:
        z=y.reshape(-1,2,h)
        u=z[:,0,:].copy()
        v=z[:,1,:].copy()
        z[:,0,:]=u+v
        z[:,1,:]=u-v
        h*=2
    return y

def switch(d):
    x=cp.arange(2**d,dtype=cp.uint32)
    count=sum(((x>>i)&1).astype(cp.float64) for i in range(d))
    eig=cp.where(x==0,1.,(2/3)**d*0.5**count)
    p=inverse(eig)**2/(eig@eig)
    k=cp.arange(d+1)
    c=1-(2/3)**d
    closed=(c*c+2*c*(2/3)**(d-k)+(5/9)**(d-k))/(1+(5/9)**d-(4/9)**d)
    diag=cp.stack([p[:2**(d-j)].mean() for j in range(d+1)])
    err=float(cp.max(abs(closed-diag)))
    assert err<1e-11
    return dict(d=d,information=float((p*cp.log(p)).mean()),error=err,
                defect=cp.log(diag).get().tolist())

# Independent discrete gauge test. Two observed square holonomies have correlation rho.
# Haar input signs. Under product output, u = rho * prod tanh(sqrt(t)*z_e)^2.
# Evaluate A-1 stably and compare the derivative to the exact posterior covariance.
def square(t,rho,q=40):
    z,w=np.polynomial.hermite_e.hermegauss(q)
    keep=(z>0)&(z<13)
    z,w=cp.asarray(z[keep]),cp.asarray(w[keep])*2/np.sqrt(2*np.pi)
    s=cp.sqrt(cp.asarray(t))*z
    w=w*cp.cosh(s)*np.exp(-t/2)
    a=cp.tanh(s)**2
    b=(a[:,None]*a).reshape(-1)
    ww=(w[:,None]*w).reshape(-1)
    wt=ww[:,None]*ww
    u=rho*b[:,None]*b
    root=cp.sqrt(1+u)
    am1=float(cp.sum(wt*u/(root+1)))
    # Cross derivative of log(1+rho prod tanh(s_x)tanh(s_y)) on one edge.
    c=rho*((1-a[:,None])**2*a).reshape(-1,1)*b/(1+u)**2
    return dict(t=t,defect=2*np.log1p(am1),rate=4*float(cp.sum(wt*root*c))/(1+am1),
                naive=4*float(cp.sum(wt*c)))

def field(n,m):
    k=cp.arange(n)
    v=cp.sin(np.pi*k/n)**2
    omega=2*cp.arcsinh(cp.sqrt((v[:,None,None]+v[None,:,None]+v+m*m/4).ravel()[1:]))
    r=cp.exp(-n*omega/2)
    v0=1/(2*cp.sinh(omega))
    c=v0*2*r/(1-r*r)
    var=v0*(1+r*r)/(1-r*r)
    exact=float(2*cp.arctanh(r).sum())
    q,w=np.polynomial.legendre.leggauss(384)
    u=np.geomspace(.001,1e4,161)
    t=cp.asarray(np.r_[np.exp(30*q),u/n])
    rates=[]
    for chunk in cp.array_split(t,69):
        a=chunk[:,None]
        rates.append(cp.sum(a*c/((1+a*(var+c))*(1+a*(var-c))),axis=1))
    y=cp.concatenate(rates).get()
    integral=float(30*w@y[:len(q)])
    assert abs(integral-exact)<1e-9*exact
    return dict(n=n,m=m,exact=exact,integral=integral,scaled_precision=u.tolist(),
        per_log_precision=y[len(q):].tolist())
sw=[switch(d) for d in [4,8,12,16,20]]
rho=.8
test=[]
for t in [.0001,.001,.01,.1,.4,1.0,2.0]:
    h=.0001*t
    row=square(t,rho,320)
    row['difference']=(square(t+h,rho,320)['defect']-square(t-h,rho,320)['defect'])/(2*h)
    row['relative_error']=abs(row['difference']/row['rate']-1)
    print(t,row['relative_error'])
    assert row['relative_error'] < 2e-7
    test.append(row)
modes=[field(n,m) for m in [0,.25] for n in [16,32,64,96]]
out=dict(device=cp.cuda.runtime.getDeviceProperties(0)['name'].decode(),
         switch=sw,square=test,rho=rho,field=modes)
(root/'benchmarks.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['device'],[(s['d'],s['information'],s['defect'][-1]) for s in sw])
print(test)
print([(s['m'],s['n'],s['exact'],s['integral']) for s in modes])
fig,axs=plt.subplots(1,3,figsize=(14,4.55),layout='constrained')
fig.suptitle('Where does the short-period trace defect accumulate?',fontsize=17,fontweight='bold')
for ax in axs:
    ax.spines[['top','right']].set_visible(False)
    ax.grid(axis='y',alpha=.25)
    ax.tick_params(labelsize=9)
a,b,c=axs
colors=['#174362','#07867d','#e38527','#9b3545']
for s,col in zip(sw[1:],colors):
    a.plot(np.arange(s['d'],-1,-1),s['defect'],'.-',label=f"d = {s['d']}",color=col)
a.set(xlim=(13.25,-.25),xlabel='Unrevealed bits',ylabel='Accumulated defect',title='Shared switch  /  matching bits')
a.legend(frameon=False)
t=np.array([p['t'] for p in test])
b.loglog(t,[p['defect'] for p in test],'o-',label='Gaussian quadrature',color=colors[0])
b.loglog(t,rho*t**4,'--',label=r'$0.8\,t^4$',color=colors[2])
b.set(xlabel='Precision t',ylabel='Accumulated defect',title='One binary gauge square')
b.legend(frameon=False,loc='upper left',fontsize=9)
for i,s in enumerate(modes):
    c.semilogx(s['scaled_precision'],s['per_log_precision'],color=colors[i%4],
               ls='--' if s['m'] else '-',label=None if s['m'] else f"n = {s['n']}")
c.set(xlabel='Precision × side length',ylabel='Defect per unit log precision',title='4D free field  /  nonzero momenta')
c.legend(frameon=False,loc='upper left',fontsize=8)
c.text(.97,.94,'Solid   m = 0\nDashed   m = 0.25',transform=c.transAxes,va='top',ha='right',fontsize=9)
fig.savefig(root/'benchmarks.png',dpi=155)
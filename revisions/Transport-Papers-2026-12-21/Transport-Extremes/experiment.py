"""Direct quantile check for the tilted square experiment. Python 3, NumPy, SciPy.

This is a floating point diagnostic, separate from the exact rational root
enclosures. The support cutoff removes the tails beyond 10 binomial standard
deviations per component. No randomness or Fourier estimate enters the
quantile calculation.
"""
from math import sqrt, pi, log, exp
import numpy as np
from scipy.special import gammaln, ndtr, ndtri

def quantile(n, eps):
    i = np.arange(max(0,int(n/2-5*sqrt(n))),min(n,int(n/2+5*sqrt(n))+1)+1,dtype=float)
    a = 2*i-n
    w = np.exp(gammaln(n+1)-gammaln(i+1)-gammaln(n-i+1)-n*log(2))
    w /= np.sum(w)
    x = ((a[:,None]+eps*a[None,:])/sqrt(n*(1+eps*eps))).ravel()
    f = (w[:,None]*w[None,:]).ravel()
    order = np.argsort(x)
    f,x = f[order],x[order]
    # Accumulate from each tail to reduce probability errors at 0 and 1.
    right = np.cumsum(f)
    right /= right[-1]
    m = np.searchsorted(x,0.)
    right[m:] = 1 - np.r_[np.cumsum(f[:m:-1])[::-1],0.]
    right = np.minimum(1.,np.maximum.accumulate(right))
    left = np.r_[0., right[:-1]]
    assert np.max(np.abs(right-left-f)) < 2e-11
    mid = np.clip(ndtr(x),left,right)
    def density(u):
        return np.exp(-0.5*ndtri(u)**2)/sqrt(2*pi)
    b = density(right)
    a = np.r_[0., b[:-1]]
    w1 = np.sum(x*(2*mid-left-right)+2*density(mid)-a-b)
    w2sq = 1+np.sum(x*x*(right-left))-2*np.sum(x*(a-b))
    assert 0 < w1 <= sqrt(w2sq)
    return w1,sqrt(w2sq)

def profile(s):
    first = 4/pi*sum(exp(-s*j*j/2)/(j*j) for j in range(1,101,2))
    second = sqrt(2*sum(exp(-s*j*j)/(j*j) for j in range(1,101)))
    return sqrt(s)*np.array([first,second])

def main():
    loc = np.array([0.982894879683137,0.959734069387741])
    print("Predicted peak positions in n/M",*loc)
    for M in (500,2000,8000):
        eps = 1/sqrt(pi*pi*M-1)
        grid = np.r_[0.30,0.50,0.75,0.90,np.arange(0.94,1.011,0.005),1.2,1.5,2.,3.]
        nlist = np.unique(np.rint(M*grid).astype(int))
        values = []
        errors = []
        for n in nlist:
            w = pi*n/sqrt(M)*np.array(quantile(int(n),eps))
            values.append(w)
            errors.append(np.abs(w-profile(n/M)))
        values = np.array(values)
        peaks = nlist[values.argmax(axis=0)]
        print("M =",M,"grid size",len(nlist),"tilt %.10g"%eps)
        print("  grid maxima at n =",*peaks, "and n/M =","%.6f %.6f"%tuple(peaks/M))
        print("  largest absolute discrepancies","%.8g %.8g"%tuple(np.max(errors,axis=0)))
        print("  at n=M     %.9f  %.9f"%tuple(values[np.searchsorted(nlist,M)]))
        if M == 8000:
            print("  limit      %.9f  %.9f"%tuple(profile(1)))
            assert np.max(errors) < .001

if __name__ == "__main__":
    main()

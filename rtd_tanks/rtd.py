"""閉鎖–閉鎖 RTD の Fourier 反転と Erlang 密度。"""
import math
import numpy as np
from scipy import fft, interpolate, optimize, special

PGRID = (.5, 1, 2, 5, 10, 20, 50, 100, 200, 500)

def variance(p):
    if p < .01:
        return 2 * sum((-p)**j / math.factorial(j+2) for j in range(10))
    return 2*(p + math.expm1(-p))/p**2

def transform(p, s):
    q = np.sqrt(1+4*s/p)
    r = (q-1)/(q+1)
    return (1-r*r)*np.exp(-2*s/(1+q))/(1-r*r*np.exp(-p*q))

class Outlet:
    def __init__(self, p, refinement=1):
        self.p = p
        self.T = 4+80/(.9+.18*p)
        # Resolve the transform down to exp(-45), then oversample the smooth curve.
        u = 1 + 90/p
        w = p/2 * u * math.sqrt(u*u-1)
        size = 1 << math.ceil(math.log2(max(4096, 2*self.T*w/math.pi)))
        self.size = size * refinement
        self.grid = np.arange(self.size+1)*(self.T/self.size)
        omega = 2*np.pi/self.T * np.arange(self.size//2+1)
        cs = transform(p,1j*omega)
        # irfft uses positive phases for inversion.
        values = fft.irfft(cs) * (self.size/self.T)
        self.values = np.r_[values,values[0]]
        self.f = interpolate.CubicSpline(self.grid, self.values, bc_type='periodic')
        self.F = self.f.antiderivative()

    def moments(self):
        # Rectangle rule on the whole period. Weight discontinuities fall in tiny tails.
        x = self.grid[:-1]
        y = self.values[:-1]
        return tuple(float(np.dot(y,(x-1)**k)*self.T/self.size) for k in (0,1,2))

def gamma_density(n,t):
    t = np.asarray(t)
    # Stirling remainder avoids subtracting terms of size n log n near t=1.
    if n < 40:
        with np.errstate(divide='ignore',invalid='ignore'):
            return np.exp(n*np.log(n)-special.gammaln(n)+special.xlogy(n-1,t)-n*t)
    inv = 1/n
    corr = inv*(1/12-inv**2*(1/360-inv**2*(1/1260-inv**2/1680)))
    with np.errstate(divide='ignore',invalid='ignore'):
        return np.where(t>0,np.exp(.5*math.log(n/(2*math.pi))-corr
                                  +(n-1)*np.log(t)-n*(t-1)),0)

if __name__ == '__main__':
    with open('moments.tsv','w') as out:
        print('Pe\tmass\tmean\tcentral_about_1\tvariance_formula',file=out)
        for p in PGRID:
            d = Outlet(p)
            mass, centered, var = d.moments()
            print(p, mass, 1+centered, var, variance(p), sep='\t',file=out)
            assert max(abs(mass-1),abs(centered),abs(var-variance(p))) < 1e-10

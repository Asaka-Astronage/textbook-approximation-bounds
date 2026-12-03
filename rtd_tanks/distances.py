"""TV by density crossings, plus a uniform-grid L1 interpolation error estimate."""
import math
import csv
import numpy as np
from scipy import optimize, special
from rtd import Outlet, PGRID, gamma_density, variance, transform

def round_n(x):
    return max(1,math.floor(x+.5))

def rules(p):
    return round_n(p/2),round_n(1/variance(p)),round_n(p/2+1)

def distances(d,n, mesh=350, auxiliary=True):
    sd = math.sqrt(variance(d.p))
    xs = np.unique(np.clip(np.r_[0,np.geomspace(1e-7,d.T,mesh),
                                1+np.linspace(-10,12,mesh)*sd,
                                1+np.linspace(-10,12,mesh)/math.sqrt(n),d.T],0,d.T))
    def diff(t):
        return d.f(t)-gamma_density(n,t)
    y = diff(xs)
    active = np.flatnonzero(abs(y)>3e-14)
    ix = np.flatnonzero(np.signbit(y[active[1:]])!=np.signbit(y[active[:-1]]))
    roots = [optimize.brentq(diff,xs[active[i]],xs[active[i+1]],xtol=2e-14) for i in ix]
    ends = np.array([0,*roots,d.T])
    cdfgap = d.F(ends)-special.gammainc(n,n*ends)
    tv = np.maximum(0,np.diff(cdfgap)).sum()
    if not auxiliary:
        return tv
    mag = abs(y)
    candidates = np.flatnonzero((mag[1:-1]>mag[:-2]) & (mag[1:-1]>=mag[2:]) &
                                (mag[1:-1]>1e-11))+1
    peaks = [mag[0],mag[-1]]
    for i in candidates:
        sol=optimize.minimize_scalar(lambda t: -abs(diff(t)),bounds=(xs[i-1],xs[i+1]),
                                     method='bounded',options={'xatol':2e-13})
        peaks.append(-sol.fun)
    return tv,max(abs(cdfgap)),max(peaks)

def cutoff(d, ub):
    h = min(.85,.8*math.sqrt(variance(d.p)))
    mass = d.F(1+h)-d.F(1-h)
    return math.ceil(1/(h*h*(1-mass-ub-.0001))),h,mass

def gamma_second_l1(n,T):
    # Total variation of g' on [0,T] from its exact stationary points.
    def deriv(t):
        if t == 0:
            return {1:-1,2:4}.get(n,0)
        return gamma_density(n,t)*((n-1)/t-n)
    z = math.sqrt(n-1)
    pts = [0,*[t for t in ((n-1-z)/n,(n-1+z)/n) if 0<t<T],T]
    return np.abs(np.diff([deriv(t) for t in pts])).sum()

def mesh_data(d):
    h=d.T/d.size
    w=np.arange(d.size//2+1)*(2*math.pi/d.T)
    cs=transform(d.p,1j*w)
    f2=math.sqrt(2*sum(abs(cs*w*w)**2))
    return h,f2

def enclosure(d,n,h,f2):
    v=d.values-gamma_density(n,d.grid)
    a,b=v[:-1],v[1:]
    pos=(np.maximum(a,0).sum()+np.maximum(b,0).sum())*.5*h
    change=(a*b<0)
    aa,bb=abs(a[change]),abs(b[change])
    pos-=.5*h*np.sum(aa*bb/(aa+bb))
    err=h*h/8*(f2+gamma_second_l1(n,d.T))+2e-11
    return pos,err

def run():
    with open('distances.tsv','w') as allout,open('minima.tsv','w') as bestout:
        w=csv.writer(allout,delimiter='\t')
        w.writerow(['Pe','N','TV','Kolmogorov','density_sup','grid_positive','grid_error'])
        v=csv.writer(bestout,delimiter='\t')
        v.writerow(['Pe','Nbest','TV','K','sup','runner_gap','N_excluded_from','h','f_interval',
                    'rule_A','loss_A','rule_B','loss_B','rule_C','loss_C','grid_separation'])
        for p in PGRID:
            d=Outlet(p)
            ns=rules(p)
            cut,h,mass=cutoff(d,min(distances(d,n,auxiliary=False) for n in ns))
            # Refine until the independent value enclosures separate the winner.
            ref=1
            while True:
                d=Outlet(p,ref)
                hh,f2=mesh_data(d)
                rows=[]
                for n in range(1,cut):
                    tv,k,sup=distances(d,n)
                    mid,err=enclosure(d,n,hh,f2)
                    rows.append((p,n,tv,k,sup,mid,err))
                    assert abs(mid-tv)<err
                ordered=sorted(rows,key=lambda row:row[2])
                first=ordered[0]
                sep=min(r[5]-r[6] for r in ordered[1:])-(first[5]+first[6])
                if sep>0:
                    break
                ref *= 2
            w.writerows(rows)
            rec=[p,*first[1:5],ordered[1][2]-first[2],cut,h,mass]
            for n in ns:
                rec.extend([n,rows[n-1][2]-first[2]])
            rec.append(sep)
            v.writerow(rec)
            allout.flush()
            bestout.flush()
            print(p,first[1:5],ns,cut,ref,sep,flush=True)
if __name__=='__main__':
    run()

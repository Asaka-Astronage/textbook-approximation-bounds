"""Certified exclusion of a discrepancy >= 2 on a compact Pe interval."""
import math, csv
from fractions import Fraction as Q
import numpy as np
import rigorous as R
from rtd import variance, Outlet
from distances import distances

def variance_round(p):
    x=R.iv(p)
    ivhalf=R.iv(1)/2
    z=x*x/(2*(x-1+(-x).exp()))+ivhalf
    assert z.l//R.S==z.h//R.S
    return z.l//R.S

def cover(a,b,w):
    p=(a+b)/2
    d=Outlet(float(p))
    l=max(1,variance_round(b)-1); u=variance_round(a)+1
    def split():
        return cover(a,p,w)+cover(p,b,w)
    if l>u:return split()
    candidates=list(range(l,u+1))
    n=min(candidates,key=lambda j:distances(d,j,auxiliary=False))
    e=distances(d,n,auxiliary=False)
    var=(b-a)/2*(2/a+Q(1,4))
    bad=[j for j in (l-1,u+1) if j>0]
    if min(distances(d,j,auxiliary=False) for j in bad) < e+2*float(var)+.0007:
        return split()
    tol=Q(1,20000)
    t0=Q(1,2)
    while (-R.iv(p)*(1-R.iv(t0)).power(2)/(4*R.iv(t0))).exp().h>R.iv(tol/16).l:
        t0/=2
    model=R.Spectral(p,p,t0,tol/10**8)
    upper=Q(R.cert_tv(p,n,tol,model).h,R.S)
    h=Q(str(.8*math.sqrt(variance(float(p))))).limit_denominator(10000)
    pmass=model.surv(1-h)-model.surv(1+h)
    denom=1-Q(pmass.h,R.S)-upper-2*var-Q(1,100000)
    if denom<=0:return split()
    cut=math.ceil(1/(h*h*denom))
    # Every rational time partition lower bounds TV, independent of crossing counts.
    sd=math.sqrt(variance(float(p)))
    ts=sorted(set([t0,Q(1),Q(16)]+[Q(str(max(float(t0),1+z*sd))).limit_denominator(10**6)
                                  for z in np.arange(-5,9.01,.125)]))
    ts=[t for t in ts if t>=t0]
    sf=[model.surv(t) for t in ts]
    fmass=[v-y for v,y in zip(sf,sf[1:])]
    low=1-1/(cut*h*h)-Q(pmass.h,R.S)
    for j in range(1,cut):
        if l<=j<=u:continue
        gs=[R.gamma_surv(j,R.iv(t)) for t in ts]
        lb=sum(max(0,(v-g+y).l) for v,g,y in zip(fmass,gs,gs[1:]))
        low=min(low,Q(lb,R.S))
    if low<=upper+2*var:return split()
    w.writerow([str(a),str(b),l,u,n,cut,str(upper),str(low),str(var)])
    return 1

if __name__=='__main__':
    with open('rounding_cover.tsv','w') as out:
        w=csv.writer(out,delimiter='\t')
        w.writerow(['p_left','p_right','common_min','common_max','witness_N','cut',
                    'center_TV_upper','outside_N_center_lower','variation_upper'])
        for a,b in [(Q(1,4),Q(1)),(Q(1),Q(2)),(Q(2),Q(4)),(Q(4),Q(6)),(Q(6),Q(8)),
                    (Q(8),Q(10)),(Q(10),Q(12))]:
            print(a,b,cover(a,b,w),flush=True);out.flush()

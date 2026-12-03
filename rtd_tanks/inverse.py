"""For fixed tank counts, minimize numerically over the positive Pe axis."""
import csv
import numpy as np
from scipy.optimize import minimize_scalar,brentq
from rtd import Outlet,variance
from distances import distances

def solve(n):
    def obj(p):
        return distances(Outlet(p,2),n,mesh=600,auxiliary=False)
    points=np.unique(np.r_[np.geomspace(.25,4*n+25,75),np.arange(max(.25,2*n-4),2*n+2,.25)])
    values=[obj(p) for p in points]
    ix=[i for i in range(1,len(values)-1) if values[i]<=min(values[i-1],values[i+1])]
    best=min((minimize_scalar(obj,bounds=(points[i-1],points[i+1]),method='bounded',
                              options={'xatol':2e-10}) for i in ix),key=lambda x:x.fun)
    var=brentq(lambda p:variance(p)-1/n,.25,3*n)
    return [n,best.x,best.fun,2*n,obj(2*n)-best.fun,var,obj(var)-best.fun,2*n-2,obj(2*n-2)-best.fun]
if __name__=='__main__':
    with open('inverse.tsv','w') as out:
        w=csv.writer(out,delimiter='\t')
        w.writerow(['N','Pe_numerical','TV','Pe_A','loss_A','Pe_B','loss_B','Pe_C','loss_C'])
        for n in (2,3,4,6,11,26,51,101,251):
            w.writerow(solve(n));out.flush()

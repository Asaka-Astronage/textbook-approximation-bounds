"""All integer candidates at every sampled Pe; discard using interval probabilities."""
import csv
import math
import numpy as np
from scipy import optimize, special
from distances import distances, rules, cutoff
from rtd import Outlet, variance

def solve(p, refinement=1):
    d=Outlet(p, refinement)
    ns=rules(p)
    ub=distances(d,ns[-1],auxiliary=False)
    cut,_,_=cutoff(d,ub)
    # Gamma likelihood ratios are monotone in t-1-log(t).
    # A fixed central event can therefore exclude a whole tail of tank counts.
    scale=math.sqrt(variance(p))
    mid=max(.0001,1-.8*scale)
    hi=optimize.brentq(lambda t:t-1-math.log(t)-(mid-1-math.log(mid)),1,20)
    disp=d.F(hi)-d.F(mid)
    def gap(n):
        return special.gammainc(n,n*hi)-special.gammainc(n,n*mid)-disp
    def first(left,right,pred):
        while right>left:
            m=(left+right)//2
            if pred(m): right=m
            else: left=m+1
        return left
    low=first(1,cut,lambda n:gap(n)>=-ub-1e-8)
    high=first(low,cut,lambda n:gap(n)>ub+1e-8)
    vals=np.arange(low,high)
    x=np.unique(np.clip(1+scale*np.linspace(-5,5,69),0,d.T))
    binmass=np.diff(d.F(x))
    exact=np.diff(special.gammainc(vals[:,None],vals[:,None]*x),axis=1)
    lb=np.maximum(0,binmass-exact).sum(axis=1)
    vals=vals[lb<=ub+1e-8]
    b=min((distances(d,n,auxiliary=False),int(n)) for n in vals)
    return b[1],b[0],ns[1],len(vals)

def crossing(a,b,n):
    def delta(p):
        d=Outlet(p,2)
        return distances(d,n,mesh=850,auxiliary=False)-distances(d,n+1,mesh=850,auxiliary=False)
    p=optimize.brentq(delta,a,b,xtol=3e-13)
    return p,distances(Outlet(p,2),n,mesh=850,auxiliary=False)

if __name__=='__main__':
    grid=np.unique(np.r_[np.arange(5,2001)/20,np.arange(201,2001)/2,
                         [2000,5000,10000,20000]])
    with open('sweep.tsv','w') as out:
        w=csv.writer(out,delimiter='\t');w.writerow(['Pe','Nbest','TV','Nvar','N_candidates'])
        for p in grid:
            w.writerow([p,*solve(p)])
    for n,a,b in [(1,.8,.9),(2,2.9,3.1),(3,4.8,5.2),(4,6.9,7.1)]:
        print(n,crossing(a,b,n))

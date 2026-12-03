"""Probe both sides of every variance-rounding switch through tank count 10000."""
import csv
from scipy.optimize import brentq
from rtd import variance
from sweep import solve

if __name__=='__main__':
    with open('switch_scan.tsv','w') as out:
        w=csv.writer(out,delimiter='\t')
        w.writerow(['switch_before_N','Pe','Nbest','TV','Nvar','N_candidates'])
        for n in range(1,10001):
            p0=brentq(lambda p:1/variance(p)-(n+.5),max(.01,2*n-2),2*n+1,xtol=2e-13)
            for delta in (-.91,-.00001,.00001):
                p=p0+delta
                if p<=.25:continue
                best,value,var,count=solve(p,refinement=2)
                assert var==(n if delta<0 else n+1)
                w.writerow([n,format(p,'.17g'),best,value,var,count])
            if n%500==0:out.flush()

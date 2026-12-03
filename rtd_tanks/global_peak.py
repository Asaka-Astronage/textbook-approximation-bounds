"""Finite interval certificates for the continuous-Pe maximization."""
import csv
from fractions import Fraction as Q
import rigorous as R
from distances import rules, distances
from rtd import Outlet

def outside():
    threshold=Q('.11190')
    def cover(a,b,w):
        p=(a+b)/2
        d=Outlet(float(p)); base=rules(float(p))[1]
        n=min(range(max(1,base-1),base+3),key=lambda n:distances(d,n,auxiliary=False))
        # Integration of (2+p/4)/p on [a,b]; use the left endpoint to bound it.
        variation=(b-a)/2*(2/a+Q(1,4))
        approx=distances(d,n,auxiliary=False)
        if float(variation)+approx < float(threshold)-.00035:
            tv=R.cert_tv(p,n,Q(1,4000))
            if Q(tv.h,R.S)+variation<threshold:
                w.writerow([str(a),str(b),n,str(p),str(Q(tv.h,R.S)),str(variation)])
                return 1
        return cover(a,p,w)+cover(p,b,w)
    with open('peak_cover.tsv','w') as out:
        w=csv.writer(out,delimiter='\t')
        w.writerow(['left','right','N','center','center_upper','variation_upper'])
        for a,b in [(Q(1,4),Q(4,5)),(Q(47,50),Q(2)),(Q(2),Q(4)),(Q(4),Q(8)),
                    (Q(8),Q(16)),(Q(16),Q(26)),(Q(26),Q(40))]:
            print('covered',a,b,cover(a,b,w),flush=True);out.flush()

def local():
    # Signs of d/dPe TV for all Pe in [0.80,0.94]; keep time boxes independent of Pe.
    # Gamma competitor exclusion uses a likelihood-ratio ordered central event.
    with open('peak_derivative.tsv','w') as out:
        w=csv.writer(out,delimiter='\t')
        w.writerow(['p_left','p_right','N','derivative_lower','derivative_upper','Nge3_lower'])
        for k in range(320,376):
            pl,ph=Q(k,400),Q(k+1,400)
            l=Q(1,128); T=Q(20)
            model=R.Spectral(pl,ph,l,Q(1,10**13),derivative=True)
            # Event {t-1-log(t)<=.193...} with left endpoint 1/2 and right endpoint in [1.75,1.8].
            # Gamma mass at least on [.5,1.75]; f mass at most on [.5,1.8].
            gl=R.gamma_surv(3,R.iv(Q(1,2)))-R.gamma_surv(3,R.iv(Q(7,4)))
            fu=model.surv(Q(1,2))-model.surv(Q(9,5))
            exclude=gl-fu
            assert exclude.l>R.iv(Q('.13')).h
            # Bound the integral beyond T of the absolute derivative of each exponential.
            # |c'| and |lambda'| bounds from the proof, split the time at T/2.
            weak=(1+R.iv(7)/R.iv(pl))
            # sum 2 e^(ph/2) exp(-lambda_i T/2)*2/lambda_i
            lambda0=model.modes[0][0]
            zero=2*R.iv(ph/2).exp()*(-lambda0*R.iv(T/2)).exp()*2/lambda0
            rest=4*R.iv(ph/2).exp()*(-R.iv(9*T/(2*ph))).exp()/(1-(-R.iv(27*T/(2*ph))).exp())/(R.iv(9)/R.iv(ph))
            late=weak*(zero+rest)
            lo=l; sums={1:R.iv(0),2:R.iv(0)}
            while lo<T:
                hi=min(T,lo*Q(65,64))
                f,fp=model.ranges(lo,hi,True)
                for n in sums:
                    diff=f-R.gamma_range(n,lo,hi)
                    v=fp if diff.l>0 else R.iv(0) if diff.h<0 else R.hull(fp,R.iv(0))
                    sums[n]+=R.iv(hi-lo)*v
                lo=hi
            for n in sums:
                bound=sums[n]+R.pm(late.h)
                print(pl,ph,n,bound,'exclude',exclude,flush=True)
                assert (bound.l>0 if n==1 else bound.h<0)
                w.writerow([str(pl),str(ph),n,str(Q(bound.l,R.S)),str(Q(bound.h,R.S)),str(Q(exclude.l,R.S))])
            out.flush()

def crossing():
    # The two rational endpoints are a priori proposals, verified by interval comparisons.
    L=Q('0.8660812195'); H=Q('0.8660812199')
    with open('peak_crossing.tsv','w') as out:
        w=csv.writer(out,delimiter='\t');w.writerow(['Pe','N','TV_lower','TV_upper'])
        for p in (L,H):
            vs=[R.cert_tv(p,n,Q(1,10**12)) for n in (1,2)]
            print(p,vs,flush=True)
            assert (vs[0].h<vs[1].l if p==L else vs[1].h<vs[0].l)
            for n,v in enumerate(vs,1):
                w.writerow([str(p),n,str(Q(v.l,R.S)),str(Q(v.h,R.S))])
if __name__=='__main__':
    import sys
    {'outside':outside,'local':local,'crossing':crossing}[sys.argv[1]]()

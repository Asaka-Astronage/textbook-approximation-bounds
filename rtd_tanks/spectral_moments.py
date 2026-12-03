"""Integrate the eigenfunction coefficients for moments, with an interval tail."""
import csv,math
from fractions import Fraction as Q
import rigorous as R
from rtd import PGRID

def integrate(p):
    R.precision(max(50,math.ceil(.22*float(p))+46))
    start=Q(1,2)
    def early(t):return (-R.iv(p*(1-t)**2/(4*t))).exp()
    while early(start).h>R.iv(Q(1,10**26)).l:start/=2
    m=R.Spectral(p,p,start,Q(1,10**29))
    t=R.iv(start)
    def factors(rate):
        z=1/rate
        return z,z*(t+z),z*(t*t+2*t*z+2*z*z)
    moments=[R.iv(0) for _ in range(3)]
    for rate,c in m.modes:
        amp=c*(-rate*t).exp()
        for j,v in enumerate(factors(rate)):
            moments[j]+=v*amp
    for j,v in enumerate(factors(m.modes[0][0])):
        moments[j]+=R.pm((v*m.tail).h)+R.I(0,(t.power(j)*early(start)).h)
    mass,mean,second=moments
    central=second-2*mean+mass
    P=R.iv(p)
    ref=2*(P-1+(-P).exp())/(P*P)
    assert mass.l<=R.S<=mass.h and mean.l<=R.S<=mean.h
    assert central.l<=ref.h and ref.l<=central.h
    residual=max((mass-1).mag(),(mean-1).mag(),(central-ref).mag())
    return [str(p),str(start),len(m.modes),*(str(Q(q,R.S)) for v in (mass,mean,central)
                                               for q in (v.l,v.h)),str(Q(residual,R.S))]
if __name__=='__main__':
    with open('spectral_moments.tsv','w') as out:
        w=csv.writer(out,delimiter='\t')
        w.writerow(['Pe','time_start','modes','mass_lo','mass_hi','mean_lo','mean_hi',
                    'central_lo','central_hi','residual_upper'])
        for p in PGRID:w.writerow(integrate(Q(p)))

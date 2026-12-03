"""Independent enclosures of the two auxiliary distances at the TV minimizing N."""
import csv, math
from fractions import Fraction as Q
import numpy as np
import rigorous as R
from certify_table import grid_outlet, lo, hi, down, up

def verify(p,n,rec):
    R.precision(max(45,math.ceil(.22*float(p))+42))
    a,b,h=map(Q,(rec['time_start'],rec['time_end'],rec['step']))
    m=int(rec['cells'])
    model=R.Spectral(p,p,a,Q(1,10**18))
    fl,fu=grid_outlet(model,a,h,m)
    t=float(a)+np.arange(m+1)*float(h)
    # Directed block products for exp(-t) at all dyadic nodes.
    k0=(-R.iv(a)).exp()
    gl=np.full(m+1,lo(Q(k0.l,R.S)));gu=np.full(m+1,hi(Q(k0.h,R.S)))
    for j in range(m.bit_length()):
        bits=(np.arange(m+1)&(1<<j))!=0
        term=(-R.iv(h*2**j)).exp()
        gl[bits]=down(gl[bits]*lo(Q(term.l,R.S)));gu[bits]=up(gu[bits]*hi(Q(term.h,R.S)))
    tl=down(t*gl);tu=up(t*gu)
    for i in range(1,n):
        c=Q(i+1,i)**(i+1)
        gl=np.maximum(0,down(down(gl*tl)*lo(c)));gu=up(up(gu*tu)*hi(c))
    vl=down(fl-gu); vu=up(fu-gl)
    lam=[x[0] for x in model.modes]
    f2=4*lam[0]*lam[1]
    fs=4*lam[0]*lam[1]*lam[2]
    if p>=8:
        k=p/2; M=lambda r:1+6/r+15/r**2+15/r**3
        den=1-4*(-R.iv(p)).exp()
        f2.h=min(f2.h,(R.iv(10*k*M(k))/den).h)
        # h_{1/2} scales from IG(shape=k/2); mode >= 1/2 for k/2>=2.
        fs.h=min(fs.h,(R.iv(60*k*M(k/2)*math.ceil(math.sqrt(float(k))))/den).h)
    g2=1 if n==1 else 16 if n==2 else Q(2*n*n,n-2)
    gs=4*n**3 if n>=3 else 16
    if n>=8:
        j=n//2
        # g_{n-j,rate n} is unimodal; certified value at its mode.
        r=n-j
        peak=R.gamma_large(r,R.iv(Q(r-1,r)),False)*R.iv(Q(n,r))
        gs=min(gs,Q((R.iv(Q(2*n*n,j-2))*peak).h,R.S))
    S0=model.surv(a);ST=model.surv(b);G0=R.gamma_surv(n,R.iv(a));GT=R.gamma_surv(n,R.iv(b))
    base=G0-S0
    zmin=lo(Q(base.l,R.S))+np.r_[0,np.cumsum((vl[:-1]+vl[1:])*(float(h)/2))]
    zmax=hi(Q(base.h,R.S))+np.r_[0,np.cumsum((vu[:-1]+vu[1:])*(float(h)/2))]
    eps=hi(h*h*(Q(f2.h,R.S)+g2)/8)+16*(m+10)*2**-52*float(b-a)*max(1,np.max(abs(vu)),np.max(abs(vl)))
    cl=lo(max(np.max(zmin),np.max(-zmax))-eps)
    cu=hi(max(np.max(zmax),np.max(-zmin))+eps+hi(h*h*(Q((2*lam[0]*lam[1]).h,R.S)+2*n*n)/8))
    cu=max(cu,hi(Q(max((1-S0).h,(1-G0).h,ST.h,GT.h),R.S)))
    sl=lo(max(np.max(vl),np.max(-vu),1 if n==1 else 0))
    su=hi(max(np.max(vu),np.max(-vl))+hi(h*h*(Q(fs.h,R.S)+gs)/8))
    # Left cutoff a<=1/2. Both terms of (lambda0+p/(4t^2)) exp[-p(1-t)^2/(4t)]
    # are increasing up to a if p*(1-a^2)>=8a.
    assert p*(1-a*a)>=8*a
    early=(lam[0]+R.iv(p/(4*a*a)))*(-R.iv(p*(1-a)**2/(4*a))).exp()
    gleft=R.gamma_range(n,Q(0),a)
    s_abs=sum((R.I(0,c.mag())*(-r*R.iv(b)).exp() for r,c in model.modes),R.iv(0))+model.tail
    s_tilt=lam[0]*(-R.iv(p*(1-b)**2/(4*b))).exp()
    late=min(s_abs.h,s_tilt.h)
    su=max(su,hi(Q(max(early.h,gleft.h,late,R.gamma_f(n,R.iv(b)).h),R.S)))
    return cl,cu,sl,su

if __name__=='__main__':
    with open('minima.tsv') as xs,open('table_certificate.tsv') as ys,open('aux_intervals.tsv','w') as out:
        w=csv.writer(out,delimiter='\t');w.writerow(['Pe','Nbest','K_lower','K_upper','sup_lower','sup_upper'])
        for mr,tr in zip(csv.DictReader(xs,delimiter='\t'),csv.DictReader(ys,delimiter='\t')):
            z=verify(Q(mr['Pe']),int(mr['Nbest']),tr)
            assert z[0]-1e-8<=float(mr['K'])<=z[1]+1e-8 and z[2]-1e-8<=float(mr['sup'])<=z[3]+1e-8
            w.writerow([mr['Pe'],mr['Nbest'],*z]);out.flush()
            print(mr['Pe'],z,flush=True)

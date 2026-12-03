"""Enclose every table entry using the real eigenfunction expansion, independently of FFT."""
import csv
import math
from fractions import Fraction as Q
import numpy as np
import rigorous as R

def down(x): return np.nextafter(x,-np.inf)
def up(x): return np.nextafter(x,np.inf)
def lo(v): return float(down(float(v)))
def hi(v): return float(up(float(v)))

def linear_positive(v,h):
    # Exact in real arithmetic: integral of positive part of linear interpolant.
    a,b=v[:-1],v[1:]
    total=(np.maximum(a,0).sum()+np.maximum(b,0).sum())*.5
    k=((a>0)&(b<0))|((a<0)&(b>0))
    aa,bb=abs(a[k]),abs(b[k])
    return (total-.5*np.sum(aa*bb/(aa+bb)))*h

def grid_outlet(model,start,step,m):
    low=[0]*(m+1); high=low.copy()
    for lam,c in model.modes:
        pos=c.l>=0
        amp=(c if pos else -c)*(-lam*R.iv(start)).exp()
        assert amp.l>=0
        fac=(-lam*R.iv(step)).exp()
        a,b=amp.l,amp.h
        for i in range(m+1):
            if b<=10**5:
                # Must still bound the omitted remainder at every later node.
                # 1e5 units per mode are included in 'extra' below.
                break
            if pos: low[i]+=a; high[i]+=b
            else: low[i]-=b; high[i]-=a
            a=a*fac.l//R.S; b=-(-b*fac.h//R.S)
    extra=model.tail.h+10**5*len(model.modes)
    fmin=down(np.array([(v-extra)/R.S for v in low]))
    fmax=up(np.array([(v+extra)/R.S for v in high]))
    return fmin,fmax

def table(p,mr):
    R.precision(max(45,math.ceil(float(p)*.22)+42))
    start=Q(1,2)
    def early(t):return (-R.iv(p)*(1-R.iv(t)).power(2)/(4*R.iv(t))).exp()
    while early(start).h>R.iv(Q(1,10**15)).l: start/=2
    model=R.Spectral(p,p,start,Q(1,10**18))
    end=Q(2)
    while model.surv(end).h>R.iv(Q(1,10**15)).l: end*=2
    lost=Q(early(start).h+model.surv(end).h,R.S)
    f2=4*model.modes[0][0]*model.modes[1][0]
    if p>=8:
        k=p/2; M=1+6/k+15/k**2+15/k**3
        alt=R.iv(10*k*M)/(1-4*(-R.iv(p)).exp())
        f2=R.I(0,min(f2.h,alt.h))
    ub2=Q(f2.h,R.S)
    cut=int(mr['N_excluded_from']); best=int(mr['Nbest'])
    # Choose a dyadic step giving small error even for the narrowest tank.
    step=Q(1,128)
    while step*step/8*(ub2+2*cut+20)>Q(1,1600000): step/=2
    m=math.ceil((end-start)/step)
    end=start+m*step
    fmin,fmax=grid_outlet(model,start,step,m)
    t=float(start)+np.arange(m+1)*float(step)
    assert Q.from_float(float(t[-1]))==end and end/step<2**50
    # Enclose exp(-t) by dyadic exponent decomposition using only directed products.
    g0=(-R.iv(start)).exp()
    gl=np.full(m+1,lo(Q(g0.l,R.S))); gu=np.full(m+1,hi(Q(g0.h,R.S)))
    idx=np.arange(m+1,dtype=np.int64)
    for j in range(m.bit_length()):
        e=(-R.iv(step*2**j)).exp()
        bits=(idx & (1<<j))!=0
        gl[bits]=down(gl[bits]*lo(Q(e.l,R.S)))
        gu[bits]=up(gu[bits]*hi(Q(e.h,R.S)))
    tl=down(t*gl);tu=up(t*gu)
    rows=[]
    for n in range(1,cut):
        # Conservative absolute bound on rounding in the two trapezoid sums, triangle
        # corrections, and final difference (nonnegative sums contain at most m terms).
        vmin=down(fmin-gu); vmax=up(fmax-gl)
        scale=max(1.,np.max(abs(vmin)),np.max(abs(vmax)))
        rnd=hi(16*(m+10)*2**-52*float(end-start)*scale+1e-290)
        g2=Q(1) if n==1 else Q(16) if n==2 else Q(2*n*n,n-2)
        disc=hi(step**2*(ub2+g2)/8)
        L=lo(linear_positive(vmin,float(step))-rnd-disc)
        U=hi(hi(linear_positive(vmax,float(step))+rnd+disc)+hi(lost))
        rows.append((float(p),n,L,U))
        c=Q(n+1,n)**(n+1)
        gl=np.maximum(0,down(down(gl*tl)*lo(c)));gu=up(up(gu*tu)*hi(c))
    h=Q(mr['h']).limit_denominator(10**9)
    mass=model.surv(1-h)-model.surv(1+h)
    tail=1-1/(cut*h*h)-Q(mass.h,R.S)
    sep=min(min(x[2] for x in rows if x[1]!=best),float(tail))-rows[best-1][3]
    assert sep>0
    return rows,[float(p),str(start),str(end),str(step),m,cut,str(h),str(tail),sep]

if __name__=='__main__':
    with open('minima.tsv') as source,open('tv_intervals.tsv','w') as out,open('table_certificate.tsv','w') as info:
        w=csv.writer(out,delimiter='\t');v=csv.writer(info,delimiter='\t')
        w.writerow(['Pe','N','lower','upper'])
        v.writerow(['Pe','time_start','time_end','step','cells','cut','halfwidth','tail_N_lower','separation'])
        for mr in csv.DictReader(source,delimiter='\t'):
            rows,rec=table(Q(mr['Pe']),mr)
            w.writerows(rows);v.writerow(rec);out.flush();info.flush()
            print(rec[:6],rec[-1],flush=True)

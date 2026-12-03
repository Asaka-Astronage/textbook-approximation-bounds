"""Fixed-point interval arithmetic and certified Danckwerts spectral evaluations.
All interval endpoints are integers in units of 10^-digits. Floats only propose work.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, pi, cos, sin, ceil, sqrt, log
from scipy.optimize import brentq

D = 46
S = 10**D

class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        assert l<=h
        self.l,self.h=l,h
    def __add__(self,b):
        b=iv(b); return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __neg__(self):
        return I(-self.h,-self.l)
    def __sub__(self,b):
        return self+(-iv(b))
    def __rsub__(self,b):
        return iv(b)+(-self)
    def __mul__(self,b):
        if isinstance(b,int):
            if b>=0: return I(self.l*b,self.h*b)
            return I(self.h*b,self.l*b)
        b=iv(b)
        v=(self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return I(min(v)//S,-(-max(v)//S))
    __rmul__=__mul__
    def __truediv__(self,b):
        if isinstance(b,int) and b>0: return I(self.l//b,-(-self.h//b))
        b=iv(b)
        assert b.l>0 or b.h<0
        return self*I(S*S//b.h,-(-S*S//b.l))
    def __rtruediv__(self,b): return iv(b)/self
    def power(self,n):
        assert n>=0
        u=iv(1); x=self
        while n:
            if n%2: u=u*x
            n//=2
            if n: x=x*x
        return u
    def exp(self):
        return I(exp_end(self.l)[0],exp_end(self.h)[1])
    def positive(self): return I(max(0,self.l),max(0,self.h))
    def mag(self): return max(-self.l,self.h)
    def __repr__(self): return '[%.15g, %.15g]'%(self.l/S,self.h/S)

@lru_cache(100000)
def exp_end(z):
    if z < -500*S:
        assert D<=190
        return (0,1)
    with localcontext() as c:
        c.prec=D+12
        t=Decimal(str(z)+'e-'+str(D))
        v=c.exp(t)
        a,b=c.next_minus(v).as_integer_ratio()
        lo=a*S//b
        a,b=c.next_plus(v).as_integer_ratio()
        return lo,-(-a*S//b)

def iv(x):
    if isinstance(x,I): return x
    if isinstance(x,int): return I(x*S,x*S)
    x=Q(x)
    return I(x.numerator*S//x.denominator,-(-x.numerator*S//x.denominator))

def hull(x,y): return I(min(x.l,y.l),max(x.h,y.h))
def pm(scale): return I(-scale,scale)

def precision(d):
    global D,S,PI
    D=d; S=10**D
    root.cache_clear(); exp_end.cache_clear()
    def atan1(n):
        a=Q(0); j=0
        while True:
            term=Q((-1)**j,(2*j+1)*n**(2*j+1))
            if abs(term) < Q(1,100*S): return hull(iv(a),iv(a+term))
            a+=term; j+=1
    PI=16*atan1(5)-4*atan1(239)

def trig(u):
    assert 0<=u.l<=u.h<2*S
    z=-(u*u)
    sn=ss=u; cn=cc=iv(1)
    for k in range(1,200):
        sn=sn*z/((2*k)*(2*k+1)); cn=cn*z/((2*k-1)*(2*k))
        ss=ss+sn; cc=cc+cn
        if max(sn.mag(),cn.mag())<=8:
            return ss+pm(sn.mag()),cc+pm(cn.mag())
    raise ArithmeticError

@lru_cache(12000)
def root(p,j):
    a=iv(p)/2
    approx=brentq(lambda u: (j*pi+2*u)*sin(u)
                   -float(p)/2*cos(u),0,pi/2)
    def fun(x):
        sn,cs=trig(x)
        return (j*PI+2*x)*sn-a*cs
    x=iv(str(approx))+pm(S//10**10)
    assert fun(I(x.l,x.l)).h<0 and fun(I(x.h,x.h)).l>0
    for _ in range(12):
        if x.h-x.l < 10**8: break
        m=(x.l+x.h)//2
        sn,cs=trig(x)
        der=(2+a)*sn+(j*PI+2*x)*cs
        y=I(m,m)-fun(I(m,m))/der
        x=I(max(x.l,y.l),min(x.h,y.h))
    return j*PI+2*x

def gamma_f(n,t):
    if n >= 35: return gamma_large(n,t,False)
    return iv(Q(n**n,factorial(n-1)))*t.power(n-1)*(-n*t).exp()

def gamma_surv(n,t):
    if n >= 35: return gamma_large(n,t,True)
    # Backward Horner / exact integer factorial normalization, no division by t.
    z=n*t
    u=iv(1)
    for k in range(n-1,0,-1):
        u=1+u*z/k
    return u*(-z).exp()

def gamma_large(n,t,survival):
    # Directed arithmetic with a floating decimal exponent for extreme Erlang tails.
    from decimal import ROUND_CEILING, ROUND_FLOOR
    def bound(up):
        with localcontext() as c:
            c.prec=D+10
            c.rounding=ROUND_CEILING if up else ROUND_FLOOR
            z=Decimal(str(t.h if up else t.l)+'e-'+str(D))*n
            negz=Decimal(str(-(t.l if up else t.h))+'e-'+str(D))*n
            ev=c.exp(negz)
            ev=c.next_plus(ev) if up else max(Decimal(0),c.next_minus(ev))
            if survival:
                u=Decimal(1)
                for k in range(n-1,0,-1): u=1+u*z/k
            else:
                u=n*z**(n-1)/factorial(n-1)
            a,b=(u*ev).as_integer_ratio()
            return -(-a*S//b) if up else a*S//b
    return I(bound(False),bound(True))

class Spectral:
    def __init__(self,pl,ph,t0,eps,derivative=False):
        self.pl,self.ph=Q(pl),Q(ph)
        self.P=hull(iv(pl),iv(ph))
        P=self.P; A=P/2; self.t0=iv(t0)
        self.modes=[]; self.dm=[]
        self.eps=Q(eps); self.variable=(pl!=ph)
        start=float(t0)/(2 if derivative else 1)
        j=max(2,ceil(sqrt(float(ph)*(float(ph)/2-log(float(eps))+4)/(9*start))))
        u=iv(t0)/(2 if derivative else 1)
        tail=2*A.exp()*(-iv(9*j*j)*u/P).exp()/(1-(-iv(9*(2*j+1))*u/P).exp())
        self.tail=tail
        self.dtail=tail*(1+iv(7)/P)
        for i in range(j):
            b=hull(root(self.pl,i),root(self.ph,i))
            b2=b*b
            den=b2+A*A+2*A
            lam=P/4+b2/P
            c=2*A.exp()*b2/den
            if i%2: c=-c
            self.modes.append((lam,c))
            if derivative:
                bp=b/den
                lp=iv(1)/4+2*b*bp/P-b2/(P*P)
                cp=c*(iv(1)/2+2/den-(2*b*bp+A+1)/den)
                self.dm.append((lp,cp))
        # Sum of independent exponentials; distributional differentiation of m factors.
        self.smooth=[iv(1)]
        for i in range(7):
            self.smooth.append(self.smooth[-1]*(2 if i else 1)*self.modes[i][0]
                               if i<len(self.modes) else iv(0))
        self.cache={}

    def surv(self,t):
        if t==0: return iv(1)
        if t not in self.cache:
            T=iv(t)
            assert T.l>=self.t0.l
            self.cache[t]=sum((c/lam*(-lam*T).exp() for lam,c in self.modes),iv(0))+pm(
                (self.tail/self.modes[0][0]).h)
        return self.cache[t]

    def ranges(self,l,r,derivative=False):
        T=hull(iv(l),iv(r))
        f=iv(0); df=iv(0)
        for i,(lam,c) in enumerate(self.modes):
            term=(-lam*T).exp()
            f+=c*term
            if derivative:
                lp,cp=self.dm[i]
                df+=(cp-c*T*lp)*term
        return f+pm(self.tail.h),df+pm(self.dtail.h)

    def center_range(self,l,r):
        # Order-five Taylor enclosure with a global convolution bound
        # for the sixth derivative. Higher spectral tails bound via y^j e^-y <= j!.
        mid=iv((l+r)/2); h=iv((r-l)/2)
        vals=[iv(0) for _ in range(6)]
        for lam,c in self.modes:
            term=c*(-lam*mid).exp()
            lh=-lam*h
            for i in range(6):
                vals[i]+=term
                if i!=5: term=term*lh/(i+1)
        # Center tail for derivatives uses half of the time for exponential decay.
        if mid.l<2*self.t0.h: return self.ranges(l,r)[0]
        rho=h/(mid/2)
        tailerr=self.tail*sum((rho.power(i) for i in range(6)),iv(0))
        remainder=self.smooth[7]*h.power(6)/720
        return vals[0]+pm(sum(v.mag() for v in vals[1:])+tailerr.h+remainder.h)

def gamma_range(n,l,r):
    low=gamma_f(n,iv(l)); high=gamma_f(n,iv(r))
    bounds=hull(low,high)
    mode=Q(n-1,n)
    if l<mode<r: bounds=hull(bounds,gamma_f(n,iv(mode)))
    return bounds

def cert_tv(p,n,tol=Q(1,10**6),model=None):
    """Outward enclosure by signed masses on sign-definite cells and interval bounds elsewhere."""
    p=Q(p); tol=Q(tol)
    if model is None:
        l=Q(1,2)
        while l>=1 or (-iv(p)*(1-iv(l)).power(2)/(4*iv(l))).exp().h>iv(tol/16).l: l/=2
        # Select a cutoff sufficient also for the Taylor derivative tail.
        model=Spectral(p,p,l,tol/10**8)
    else:
        l=Q(model.t0.l,S)
    early=(-iv(p)*(1-iv(l)).power(2)/(4*iv(l))).exp()
    r=Q(2)
    while model.surv(r).h>iv(tol/16).l: r*=2
    late=model.surv(r)
    # A cell can use bounds from a pointwise enclosure OR from its total outgoing mass.
    def visit(a,b,depth):
        width=iv(b-a)
        mass=model.surv(a)-model.surv(b)
        gm=gamma_surv(n,iv(a))-gamma_surv(n,iv(b))
        net=mass-gm
        if mass.h<iv(tol/128).l and a>=1:
            return I(max(0,net.l),max(0,mass.h))
        fr=model.ranges(a,b)[0]
        gr=gamma_range(n,a,b)
        diff=fr-gr
        if diff.l>0: return net
        if diff.h<0: return iv(0)
        if p>8 and len(model.modes)>=7:
            diff=model.center_range(a,b)-gr
            if diff.l>0: return net
            if diff.h<0: return iv(0)
        lower=max(0,net.l)
        upper=min(mass.h,(width*diff.positive()).h,net.h+(width*(-diff).positive()).h)
        if upper-lower<=iv(tol/128).l or depth>=45:
            return I(lower,max(lower,upper))
        m=(a+b)/2
        return visit(a,m,depth+1)+visit(m,b,depth+1)
    total=visit(l,r,0)
    return I(total.l,total.h+early.h+late.h)

precision(D)

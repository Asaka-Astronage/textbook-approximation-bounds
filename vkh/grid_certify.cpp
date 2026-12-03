#include "interval.hpp"

namespace cert {
// e^{-x} on [0,infinity). For x>64 use e^{-64}<2^{-90}.
// The test includes the point x=64 in the Taylor branch.
I expminus_point(double x){
    if(x<0) throw std::runtime_error("negative exponential argument");
    if(x>64) return {0,0x1p-90};
    I v=I(x)*I(1./128), term(1), sum(1);
    for(int k=1;k<=18;k++){term=term*v/I(k);sum=sum+term;}
    sum=sum+I(0,0x1p-70);
    I out=I(1)/sum;
    for(int k=0;k<7;k++) out=out*out;
    return out;
}
I flux_at_grid(double z){
    if(z<=1){
        I s(1),c(1),st(1),ct(1),v=I(z)*I(z);
        for(int k=1;k<=12;k++){
            st=st*v/I((2*k)*(2*k+1));s=s+st;
            ct=ct*v/I((2*k-1)*(2*k));c=c+ct;
        }
        // At z<=1 both positive series have tails below 2/26!.
        return (c+I(0,0x1p-86))/(s+I(0,0x1p-86));
    }
    I e=expminus_point(2*z);
    return I(z)*(I(1)+I(2)*e/(I(1)-e));
}
I positive_part(I a){return {std::max(0.,a.lo),std::max(0.,a.hi)};}
I quintic_residual(I H,I q,I E,double xl,double xr,I ul,I ur,I pl,I pr){
    I h=I(xr)-I(xl), hh=h*h, prefactor=H*H/q;
    I bl=q+(ul-E*(I(1)-I(xl))), br=q+(ur-E*(I(1)-I(xr)));
    I fl=prefactor*positive_part(ul)*positive_part(bl);
    I fr=prefactor*positive_part(ur)*positive_part(br);
    I c2=hh*fl*I(.5), du=ur-ul-h*pl-c2;
    I dp=h*(pr-pl)-I(2)*c2, df=hh*(fr-fl);
    std::array<I,6> a{ul,h*pl,c2,I(10)*du-I(4)*dp+df*I(.5),
        -I(15)*du+I(7)*dp-df,I(6)*du-I(3)*dp+df*I(.5)};
    std::array<I,6> b=a;
    b[0]=bl; b[1]=h*(pl+E);
    // b is q times the reconstructed B concentration.
    std::array<I,11> residual;
    for(int k=0;k<=10;k++){
        I prod(0);
        for(int j=std::max(0,k-5);j<=std::min(5,k);j++) prod=prod+a[j]*b[k-j];
        residual[k]=-prefactor*prod;
        if(k<=3) residual[k]=residual[k]+I((k+2)*(k+1))*a[k+2]/hh;
    }
    I r=residual[10];
    for(int k=9;k>=0;k--) r=residual[k]+I(0,1)*r;
    // The six Bernstein coefficients are determined by endpoint values,
    // first derivatives, and second derivatives on this segment.
    auto range=[&](I l,I u,I plocal,I prlocal){
        I hl=h*plocal/I(5), hr=h*prlocal/I(5);
        I bound=hull(hull(l,u),hull(l+hl,u-hr));
        return hull(bound,hull(l+I(2)*hl+hh*fl/I(20),u-I(2)*hr+hh*fr/I(20)));
    };
    I ar=range(ul,ur,pl,pr), bRange=range(bl,br,pl+E,pr+E);
    I clip=I(mag(bRange))*positive_part(-ar)+I(mag(ar))*positive_part(-bRange);
    I defect=I(mag(r))+prefactor*clip;
    return h*(I(1)-(I(xl)+I(xr))*I(.5))*defect;
}
} // namespace cert

// Numeric inputs are exact binary64 values. out = E interval, V interval, rho interval.
extern "C" int grid_certificate(double H0,double q0,double E0,double z,int n,
                                const double* x,const double* a,const double* p,double* out){
    using namespace cert;
    try{
        check_arithmetic();
        I H(H0),q(q0),E(E0),cap=I(1)+q;
        I ratio=I(z)/H;
        I v=hull(flux_at_grid(z),I(1)+q*(I(1)-ratio*ratio));
        v.lo=std::max(1.,v.lo);
        v.hi=std::min({cap.hi,flux_at_grid(H0).hi,v.hi});
        I e(v.lo,std::min(cap.hi,flux_at_grid(H0).hi));
        I q2=I(2)*q;
        I root(down(std::sqrt(q2.lo)),up(std::sqrt(q2.hi)));
        I arg=H/(I(2)*root*cap);
        I sat=cap-I(2)*q*expminus_point(arg.lo);
        e.lo=std::max(e.lo,sat.lo);
        if(n){
            if(n<2 || x[0]!=0 || x[n-1]!=1 || p[0]!=-E0) return 1;
            I total(0);
            for(int i=0;i<n-1;i++){
                if(!(x[i]<x[i+1])) return 1;
                total=total+quintic_residual(H,q,E,x[i],x[i+1],
                    i==0?1:a[i],i+1==n-1?0:a[i+1],p[i],p[i+1]);
            }
            I approx=inflate(E,total.hi);
            e.lo=std::max(e.lo,approx.lo); e.hi=std::min(e.hi,approx.hi);
        }
        if(e.lo>e.hi || v.lo>v.hi) return 1;
        I rho=I(1)-v/e;
        out[0]=e.lo;out[1]=e.hi;out[2]=v.lo;out[3]=v.hi;
        out[4]=std::max(0.,rho.lo);out[5]=rho.hi;
        return out[4]>out[5];
    }catch(const std::exception&){return 1;}
}

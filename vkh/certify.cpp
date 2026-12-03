// Interval shooting certificate. Requires IEEE binary64, round-to-nearest,
// gradual underflow, and -ffp-contract=off (see certify.sh).
#include "interval.hpp"

namespace cert {
// First derivatives with respect to z and t. The l1 norm is submultiplicative.
struct Jet {
    I v,z,t;
    Jet()=default;
    Jet(double x):v(x){}
    Jet(I x):v(x){}
    Jet(I x,I dz,I dt):v(x),z(dz),t(dt){}
};
Jet operator+(Jet a,Jet b){return {a.v+b.v,a.z+b.z,a.t+b.t};}
Jet operator-(Jet a){return {-a.v,-a.z,-a.t};}
Jet operator-(Jet a,Jet b){return a+(-b);}
Jet operator*(Jet a,Jet b){return {a.v*b.v,a.v*b.z+a.z*b.v,a.v*b.t+a.t*b.v};}
Jet operator*(I x,Jet a){return {x*a.v,x*a.z,x*a.t};}
Jet operator/(Jet a,Jet b){
    I v=a.v/b.v;
    return {v,(a.z-v*b.z)/b.v,(a.t-v*b.t)/b.v};
}
double mag(Jet a){return up(up(mag(a.v)+mag(a.z))+mag(a.t));}
Jet inflate(Jet a,double err){return {inflate(a.v,err),inflate(a.z,err),inflate(a.t,err)};}
I value(I a){return a;}
I value(Jet a){return a.v;}

// exp(2z) for 1/2 <= z <= 7. Taylor remainder for exp(z/16),
// z/16 <= 1/2, is at most 2*(1/2)^19/19! < 2^-70.
I exp2z(I z){
    if(z.lo<0 || z.hi>7) throw std::runtime_error("exponential domain");
    I y=z*I(1./16), term(1), sum(1);
    for(int k=1;k<=18;k++){term=term*y/I(k);sum=sum+term;}
    sum=sum+I(0,0x1p-70);
    for(int k=0;k<5;k++) sum=sum*sum;
    return sum;
}
I phi_at(double z){I e=exp2z(I(z));return I(z)*(e+I(1))/(e-I(1));}
I phi(I z){return {phi_at(z.lo).lo,phi_at(z.hi).hi};}
Jet phi(Jet z){
    I v=phi(z.v), coth=v/z.v;
    I slope=coth+z.v*(I(1)-coth*coth);
    return {v,slope*z.z,slope*z.t};
}

// A second-order parameter jet with factorial-scaled diagonal entries.
struct Hess {
    I v,z,t,zz,zt,tt;
    Hess()=default;
    Hess(double x):v(x){}
    Hess(I x):v(x){}
    Hess(I v_,I z_,I t_,I zz_=0,I zt_=0,I tt_=0)
      :v(v_),z(z_),t(t_),zz(zz_),zt(zt_),tt(tt_){}
};
Hess operator+(Hess a,Hess b){return {a.v+b.v,a.z+b.z,a.t+b.t,a.zz+b.zz,a.zt+b.zt,a.tt+b.tt};}
Hess operator-(Hess a){return {-a.v,-a.z,-a.t,-a.zz,-a.zt,-a.tt};}
Hess operator-(Hess a,Hess b){return a+(-b);}
Hess operator*(Hess a,Hess b){
    return {a.v*b.v,a.z*b.v+a.v*b.z,a.t*b.v+a.v*b.t,
        a.zz*b.v+a.z*b.z+a.v*b.zz,a.zt*b.v+a.z*b.t+a.t*b.z+a.v*b.zt,
        a.tt*b.v+a.t*b.t+a.v*b.tt};
}
Hess operator*(I s,Hess a){return {s*a.v,s*a.z,s*a.t,s*a.zz,s*a.zt,s*a.tt};}
Hess operator/(Hess a,Hess b){
    I v=a.v/b.v, z=(a.z-v*b.z)/b.v, t=(a.t-v*b.t)/b.v;
    return {v,z,t,(a.zz-z*b.z-v*b.zz)/b.v,
        (a.zt-z*b.t-t*b.z-v*b.zt)/b.v,(a.tt-t*b.t-v*b.tt)/b.v};
}
double mag(Hess a){
    return up(up(up(mag(a.v)+mag(a.z))+up(mag(a.t)+mag(a.zz)))+up(mag(a.zt)+mag(a.tt)));
}
Hess inflate(Hess a,double e){
    return {inflate(a.v,e),inflate(a.z,e),inflate(a.t,e),inflate(a.zz,e),
        inflate(a.zt,e),inflate(a.tt,e)};
}
I value(Hess a){return a.v;}
Hess phi(Hess a){
    I v=phi(a.v), coth=v/a.v, diff=I(1)-coth*coth;
    I first=coth+a.v*diff, half_second=diff*(I(1)-v);
    return {v,first*a.z,first*a.t,first*a.zz+half_second*a.z*a.z,
        first*a.zt+I(2)*half_second*a.z*a.t,first*a.tt+half_second*a.t*a.t};
}

template<class S> struct State {S a,p,w,s;};
// w=M*b, p=a', s=w'. Thus a''=aw and w''=beta*aw.
template<class S> struct Problem {State<S> y; S beta;};
template<class S> Problem<S> trial(S z,S t,I c) {
    S v=phi(z), delta=S(c/(I(1)-c)), T=v*(S(1)+delta);
    return {{S(1),-T,z*z*(S(1)-t),S(0)},z*z*t/(delta*v)};
}

// Uniform power-series majorant for the remainder, including differentiated
// equations in the Jet case. h and R are binary powers (h <= 1/16).
template<int N,class S> bool step(State<S>& y,S beta,double h,I* during=nullptr) {
    constexpr int R=4;
    std::array<S,N+1> a,w;
    a[0]=y.a; a[1]=I(h)*y.p; w[0]=y.w; w[1]=I(h)*y.s;
    for(int n=0;n<N-1;n++){
        S sum=a[0]*w[n];
        for(int k=1;k<=n;k++) sum=sum+a[k]*w[n-k];
        a[n+2]=(I(h*h)/I((n+1)*(n+2)))*sum;
        w[n+2]=beta*a[n+2];
    }
    double L=std::max(1.,mag(beta));
    double B=0, tail=0, power=1;
    for(int n=0;n<=N;n++,power*=R){
        double un=std::max(mag(a[n]),up(mag(w[n])/L));
        double bn=up(un*power);
        B=std::max(B,bn);
        if(n>=N/2) tail=std::max(tail,bn);
    }
    if(up(up(h*h*R*R*L)*B)>N+1) return false;
    // power=R^(N+1). For |u|<=1 the tails of value and
    // scaled derivative are bounded by 2*S/power and 2*(N+2)*S/power.
    double err=up(2*tail/power);
    double errp=up((N+2)*err/h);
    S da=a[N], dp=I(N)*a[N];
    for(int k=N-1;k>=2;k--){da=da+a[k];dp=dp+I(k)*a[k];}
    if(during){
        double motion=0;
        for(int k=1;k<=N;k++) motion=up(motion+mag(value(a[k])));
        *during=inflate(value(y.a),up(motion+err));
    }
    const S daFull=inflate(da,err), dpFull=inflate(I(1/h)*dp,errp);
    y={y.a+(a[1]+daFull), y.p+dpFull,
       y.w+(w[1]+beta*daFull), y.s+beta*dpFull};
    return true;
}

struct Result {bool complete=false, crossed=false, positive=false;};
template<int N,class S>
Result flow(Problem<S>& pr,int steps,bool stop_at_crossing,bool track_positive=false) {
    bool positive=true;
    for(int i=0;i<steps;i++){
        if(mag(pr.y.a)>1e5 || mag(pr.y.w)>1e7) return {};
        I tube;
        if(!step<N>(pr.y,pr.beta,1./steps,track_positive?&tube:nullptr)) return {};
        if(track_positive && tube.lo<=0) positive=false;
        if(stop_at_crossing){
            if(value(pr.y.a).hi<0) return {false,true,false};
            if(value(pr.y.a).lo>0 && value(pr.y.p).lo>0 &&
               value(pr.y.w).lo>0 && value(pr.y.s).lo>0) return {};
        }
    }
    return {true,value(pr.y.a).hi<0,positive};
}

struct Cell {I z,t;};
struct Stats {uint64_t coarse=0,centered=0,visited=0,left=0;};
struct Region {
    bool empty=true;
    I z,t;
    void add(Cell box){
        if(empty){z=box.z;t=box.t;empty=false;}
        else {z=hull(z,box.z);t=hull(t,box.t);}
    }
};

// This scalar comparison trajectory starts above every positive trial in
// the rectangle, with larger p(0), w(0), and beta. If it crosses zero,
// no physical flux in the rectangle reaches the tested relative error.
bool coarse_excludes(Cell box,I c){
    I v=phi(box.z), delta=c/(I(1)-c), T=v*(I(1)+delta);
    I w=box.z*box.z*(I(1)-box.t), beta=box.z*box.z*box.t/(delta*v);
    Problem<I> pr={{1,-T.lo,w.hi,0}, beta.hi};
    auto attempt=pr;
    if(flow<8>(attempt,16,true).crossed) return true;
    return flow<10>(pr,32,true).crossed;
}

// Centered form for F=a(1), using interval first variations over the box.
bool centered_excludes(Cell box,I c){
    const double zm=mid(box.z),tm=mid(box.t);
    auto pr=trial(I(zm),I(tm),c);
    if(!flow<14>(pr,32,false).complete) return false;
    auto jet=trial(Jet(box.z,1,0),Jet(box.t,0,1),c);
    if(!flow<10>(jet,32,false).complete) return false;
    Jet f=jet.y.a;
    I bound=pr.y.a+f.z*(box.z-I(zm))+f.t*(box.t-I(tm));
    return bound.hi<0;
}

void cover(I c,double resolution,Region& remainder,Stats& count){
    std::vector<Cell> stack={{{0.5,7.0},{0,1}}};
    while(!stack.empty()){
        Cell b=stack.back();stack.pop_back();count.visited++;
        if(count.visited%50000==0)
            std::cerr<<"visited "<<count.visited<<", z="<<b.z<<", t="<<b.t
                     <<", unresolved="<<count.left<<std::endl;
        if(coarse_excludes(b,c)){count.coarse++;continue;}
        if(width(b.z)<=.10 && width(b.t)<=.025 && centered_excludes(b,c)){
            count.centered++;continue;
        }
        if(width(b.z)<=resolution && width(b.t)<=resolution/4){
            count.left++;remainder.add(b);continue;
        }
        if(width(b.z)>4*width(b.t)){
            double m=mid(b.z);
            stack.push_back({{b.z.lo,m},b.t});stack.push_back({{m,b.z.hi},b.t});
        } else {
            double m=mid(b.t);
            stack.push_back({b.z,{b.t.lo,m}});stack.push_back({b.z,{m,b.t.hi}});
        }
    }
}

void witness(I c){
    I z=I(21482473)/I(10000000),t=I(20207563)/I(100000000);
    auto p=trial(z,t,c);
    // Verify positivity using negative p throughout via positivity of a up
    // to the final step; the last time cell is treated with the derivative.
    bool okay=true;
    for(int i=0;i<64;i++){
        I range;
        auto start=p.y;
        if(!step<16>(p.y,p.beta,1./64,&range)) throw std::runtime_error("witness Taylor");
        if(range.lo<=0){
            // w>=0 as long as a>=0, but a negative excursion could hide
            // between nodes. Independently enclose p using the same step's
            // Taylor tube by lifting to a direct bound on |a*w|.
            // Enclose w via w=w_start+h*s_start+beta*(a-a_start-h*p_start).
            I time(0,1./64);
            I w=start.w+time*start.s+p.beta*(range-start.a-time*start.p);
            I slope=start.p+time*range*w;
            if(slope.hi>=0 || p.y.a.lo<=0) okay=false;
        }
    }
    std::cout<<"witness c="<<c<<" a(1)="<<p.y.a<<" positive="<<okay<<"\n";
    if(!okay || p.y.a.lo<=0) throw std::runtime_error("lower witness");
}

I intersect(I a,I b){
    I r(std::max(a.lo,b.lo),std::min(a.hi,b.hi));
    if(r.lo>r.hi) throw std::runtime_error("lost nonempty intersection");
    return r;
}
Hess hessian(Cell b,I c){
    auto pr=trial(Hess(b.z,1,0),Hess(b.t,0,1),c);
    if(!flow<14>(pr,64,false).complete) throw std::runtime_error("Hessian flow");
    return pr.y.a;
}
void critical(){
    // The lower-threshold global cover places all maximizers inside
    // the following enlarged rectangle, also after rescaling t by delta*/delta_lo.
    Cell b={{2.1478,2.1487},{.20198,.20218}};
    I clo=I(2795462188.)/I(100000000000.),chi=I(27954622.)/I(1000000000.);
    I c=hull(clo,chi);
    for(int round=0;round<6;round++){
        double zm=mid(b.z), tm=mid(b.t);
        Hess f=hessian(b,c);
        I zz=I(2)*f.zz,zt=f.zt,tt=I(2)*f.tt;
        I det=zz*tt-zt*zt;
        std::cout<<"Hessian zz="<<zz<<" zt="<<zt<<" tt="<<tt<<" det="<<det<<"\n";
        if(zz.hi>=0 || det.lo<=0) throw std::runtime_error("concavity");
        // Vary c with z,t held fixed. The z slot now carries d/dc.
        Jet cj(c,1,0), delta=cj/(Jet(1)-cj), v(phi(b.z)), zj(b.z), tj(b.t);
        Problem<Jet> cp={{1,-v*(Jet(1)+delta),zj*zj*(Jet(1)-tj),0},zj*zj*tj/(delta*v)};
        if(!flow<14>(cp,256,false).complete || cp.y.a.z.hi>=0)
            throw std::runtime_error("threshold derivative");
        if(round==0) std::cout<<"F_c="<<cp.y.a.z<<"\n";
        // The averaged Hessian on the segment to the stationary point
        // has these same entrywise bounds.
        Hess g=hessian({I(zm),I(tm)},c);
        I dz=(zt*g.t-tt*g.z)/det, dt=(zt*g.z-zz*g.t)/det;
        double cm=mid(c);
        auto center=trial(I(zm),I(tm),I(cm));
        if(!flow<16>(center,32,false).complete) throw std::runtime_error("center trajectory");
        I fm=center.y.a+f.z*(b.z-I(zm))+f.t*(b.t-I(tm));
        c=intersect(c,I(cm)-fm/cp.y.a.z);
        b={intersect(b.z,I(zm)+dz),intersect(b.t,I(tm)+dt)};
    }
    I v=phi(b.z),sigma=(c/(I(1)-c))*v/b.t,q=v-I(1)+sigma;
    I h2=b.z*b.z*q/sigma, H(down(std::sqrt(h2.lo)),up(std::sqrt(h2.hi)));
    std::cout<<"stationary rho="<<c<<" z="<<b.z<<" t="<<b.t<<" Ei="<<q+I(1)
             <<" Ha="<<H<<" E="<<v/(I(1)-c)<<" V="<<v<<"\n";
}

void signed_branch(){
    // All parameters in [17,18] must extend to x=1 for the IVT.
    for(int k=0;k<8;k++){
        I E(17+k/8.,17+(k+1)/8.);
        Problem<I> pr={{1,-E,I(2)-E,0},1};
        if(!flow<14>(pr,64,false).complete) throw std::runtime_error("signed tube");
    }
    for(double e:{17.,18.}){
        Problem<I> pr={{1,-e,2-e,0},1};
        if(!flow<14>(pr,64,false).complete) throw std::runtime_error("signed endpoint");
        std::cout<<"signed E="<<e<<" a(1)="<<pr.y.a<<"\n";
        if(e==17?pr.y.a.hi>=0:pr.y.a.lo<=0) throw std::runtime_error("signed bracket");
    }
}
void verify(){
    signed_branch();
    const I clo=I(2795462188.)/I(100000000000.);
    const I chi=I(27954622.)/I(1000000000.);
    witness(clo);
    Region lower,upper;
    Stats lc,uc;
    cover(clo,0.00005,lower,lc);
    cover(chi,0.000001,upper,uc);
    std::cout<<"lower cover visited="<<lc.visited<<" coarse="<<lc.coarse
             <<" centered="<<lc.centered<<" remaining="<<lc.left
             <<" z="<<lower.z<<" t="<<lower.t<<"\n";
    std::cout<<"upper cover visited="<<uc.visited<<" coarse="<<uc.coarse
             <<" centered="<<uc.centered<<" remaining="<<uc.left<<"\n";
    if(lower.empty || !upper.empty) throw std::runtime_error("global cover");
    const I cs=hull(clo,chi);
    I tstar=lower.t*(cs/(I(1)-cs))/(clo/(I(1)-clo));
    if(lower.z.lo<2.1478 || lower.z.hi>2.1487 || tstar.lo<.20198 || tstar.hi>.20218)
        throw std::runtime_error("critical search rectangle");
    critical();
}
} // namespace cert

int main(int argc,char** argv){
    using namespace cert;
    check_arithmetic();
    std::cout<<std::setprecision(17);
    if(argc<2) return 2;
    std::string mode=argv[1];
    if(mode=="verify"){verify();return 0;}
    if(mode=="critical"){critical();return 0;}
    if(mode=="signed"){signed_branch();return 0;}
    if(argc<4) return 2;
    // Exact positive integers up to 2^53 are accepted as rational input.
    auto integer=[](const char* str){
        std::string s(str);
        if(s.empty()||s.find_first_not_of("0123456789")!=std::string::npos)
            throw std::runtime_error("integer required");
        auto n=std::stoull(s);
        if(n>9007199254740992ull) throw std::runtime_error("integer outside binary64");
        return I(static_cast<double>(n));
    };
    I c=integer(argv[2])/integer(argv[3]);
    if(mode=="witness"){witness(c);return 0;}
    if(mode!="cover" || argc!=5) return 2;
    Region region;Stats count;
    cover(c,std::stod(argv[4]),region,count);
    std::cout<<"threshold="<<c<<" visited="<<count.visited<<" coarse="<<count.coarse
             <<" centered="<<count.centered<<" remaining="<<count.left<<"\n";
    if(!region.empty){
        I v=phi(region.z), sigma=(c/(I(1)-c))*v/region.t;
        I q=v-I(1)+sigma;
        I h2=region.z*region.z*q/sigma;
        std::cout<<"remaining z="<<region.z<<" t="<<region.t<<" Ei="<<q+I(1)
                 <<" Ha^2="<<h2<<"\n";
    }
}

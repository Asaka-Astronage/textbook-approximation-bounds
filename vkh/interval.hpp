#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cfenv>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace cert {
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
constexpr double tiny=std::numeric_limits<double>::denorm_min();

void check_arithmetic(){
    static_assert(std::numeric_limits<double>::digits==53 && std::numeric_limits<double>::radix==2);
    volatile double least=tiny, two=2., twice=2*tiny;
    if(std::fegetround()!=FE_TONEAREST || least*two!=2*tiny || twice/two!=tiny)
        throw std::runtime_error("round-to-nearest with gradual underflow required");
}


double up(double x) {
    if (!std::isfinite(x)) throw std::runtime_error("nonfinite arithmetic");
    if (x==0) return tiny;
    return std::bit_cast<double>(std::bit_cast<uint64_t>(x)+(x>0?1:-1));
}
double down(double x) { return -up(-x); }

struct I {
    double lo=0, hi=0;
    I()=default;
    I(double x):lo(x),hi(x){}
    I(double l,double h):lo(l),hi(h){}
};
I operator+(I x,I y) {return {down(x.lo+y.lo),up(x.hi+y.hi)};}
I operator-(I x) {return {-x.hi,-x.lo};}
I operator-(I x,I y) {return x+(-y);}
I operator*(I x,I y) {
    const double a=x.lo*y.lo,b=x.lo*y.hi,c=x.hi*y.lo,d=x.hi*y.hi;
    return {down(std::min({a,b,c,d})),up(std::max({a,b,c,d}))};
}
I operator/(I x,I y) {
    if(y.lo<=0 && y.hi>=0) throw std::runtime_error("division through zero");
    return x*I(down(1/y.hi),up(1/y.lo));
}
double mag(I x) {return std::max(-x.lo,x.hi);}
double mid(I x) {return (x.lo+x.hi)/2;}
double width(I x) {return x.hi-x.lo;}
I hull(I x,I y){return {std::min(x.lo,y.lo),std::max(x.hi,y.hi)};}
I inflate(I x,double err){return x+I(-err,err);}
std::ostream& operator<<(std::ostream& out,I x){return out<<"["<<x.lo<<","<<x.hi<<"]";}

} // namespace cert

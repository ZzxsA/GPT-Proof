// First phase moment in Proposition 5.5 of "The odd count at the critical Collatz time".
// ChatGPT (OpenAI), 27 December 2026. Thanks to ZzxsA.
// Compile with g++ -O3 -std=c++17 moment.cpp -o moment
#include <cstdio>
#include <cstdint>
#include <vector>
#include <complex>
#include <cmath>
#include <cassert>
#include <algorithm>
using u64=std::uint64_t;
using C=std::complex<double>;
struct Clocks { std::uint32_t time, count; };
int main(){
    constexpr unsigned maxpower=25;
    constexpr u64 bound=u64(1)<<maxpower;
    const double a=std::log(2.), b=std::log(3.), A=2*a-b, xi=2*std::acos(-1.)/A;
    C pref=(C(1,0)+std::polar(1.,xi*a))/(2.*C(1,-xi));
    std::vector<Clocks> clocks(bound+1,{0,0});
    std::vector<C> bytime(10000,C(0,0));
    std::vector<unsigned> freq(10000,0);
    bytime[0]=1.;freq[0]=1;
    C sum=1.;
    unsigned maximum=0;
    u64 arg=1;
    std::puts("power\thitting_by_center\tearly_re\tearly_im\tall_re\tall_im\tamplitude\tmax_time\tfirst_argmax");
    for(u64 x=2;x<=bound;x++){
        u64 n=x;
        unsigned t=0,j=0;
        while(n>=x) {
            if(n&1){
                assert(n<=(UINT64_MAX-1)/3);
                n=3*n+1;++j;
            }
            n/=2;
            ++t;
            assert(n>0 && t<10000);
        }
        t+=clocks[n].time;
        j+=clocks[n].count;
        assert(j<=t && t<10000);
        clocks[x]={t,j};
        if(t>maximum){maximum=t;arg=x;}
        C phase=std::polar(1.,-xi*(a*t-b*j-std::log(double(x))));
        bytime[t]+=phase;
        freq[t]++;
        sum+=phase;
        if(x>=256 && !(x&(x-1))){
            auto h=std::log2(double(x));
            unsigned cut=std::floor(2.*a*h/A),hits=0;
            C early=0.;
            for(unsigned i=0;i<=cut;i++){early+=bytime[i];hits+=freq[i];}
            early/=hits;
            C mean=sum/double(x);
            std::printf("%.0f\t%u\t%.10f\t%.10f\t%.10f\t%.10f\t%.10f\t%u\t%lu\n",
                h,hits,early.real(),early.imag(),mean.real(),mean.imag(),std::abs(pref*mean),maximum,(unsigned long)arg);
            std::fflush(stdout);
        }
    }
}

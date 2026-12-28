// ChatGPT (OpenAI), 28 December 2026. Thanks to ZzxsA.
// Independent integer check, GNU C++17. No OpenMP required.
// g++ -O3 -std=c++17 integers.cpp -o integers && ./integers > integers.tsv
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error "Use assertions"
#endif
using Big = unsigned __int128;
using Count = std::uint64_t;

Big step(Big x) {
    return (x % 2 == 0) ? x/2 : x + x/2 + 1;
}
Big direct(Big x,int steps) {
    while (steps-- > 0) x = step(x);
    return x;
}

// Compute affine maps by sampling the first two representatives.
template<unsigned k> struct Blocks {
    static constexpr unsigned size=1u<<k;
    unsigned slope[size], value[size];
    Blocks() {
        for(unsigned i=0;i<size;i++) {
            Big y=direct(i,k), z=direct(i+size,k);
            assert(z>y && z<(1u<<24));
            value[i]=unsigned(y);
            slope[i]=unsigned(z-y);
            assert(apply(123*size+i)==direct(123*size+i,k));
        }
    }
    Big apply(Big x) const {
        unsigned i=unsigned(x%size);
        return value[i]+slope[i]*(x/size);
    }
};

int main() {
    Blocks<8> table;
    Blocks<4> half;
    Blocks<3> triple;
    // (2/sqrt(3))^t = (4/3)^(t/2) = 1 / (3/4)^(t/2).
    // Find the exact floor by division using a scaled numerator.
    std::cout<<"t\tB1\todd1\tpair1\tones\ttwos";
    for(int i=1;i<=8;i++) std::cout<<"\tout_"<<3*i<<"\tpair_"<<3*i;
    std::cout<<std::endl;
    for (int t=12;t<=144;t+=12) {
        // Split 3^(t/2) at 3^24. Divide 2^(t-k) by the first factor,
        // then restore k bits with the exact correction from the remainder.
        Big a=1,b=1;
        for(int i=0;i<t/2;i++) {
            if(i<24) a*=3;
            else b*=3;
        }
        int k=(t<48)?t:48;
        Big first=Big(1)<<(t-k);
        Big quotient=((first/a)<<k)+(((first%a)<<k)/a);
        // floor(floor(2^t/a)/b) = floor(2^t/(a*b)).
        Big last=quotient/b;
        assert(last>0 && last<(Big(1)<<30));
        Count M=Count(last), odd=0, pair=0, ones=0, twos=0;
        Count outside[8]={}, pairs[8]={};
        for (Count n=1;n<=M;n++) {
            Big y=n;
            if(t%8) y=half.apply(y);
            for(int i=0;i<t/8;i++) y=table.apply(y);
            odd+=(y%2==1);
            pair+=((y%2) & (step(y)%2));
            ones+=(y==1);
            twos+=(y==2);
            bool sample=n%123457==0 || n<=1024 || n==M;
            if(sample) assert(y==direct(n,t));
            // This asserted bound and (3/2)^25 < 2^15 ensure ample space.
            assert(y<(Big(1)<<110));
            for(int i=0;i<8;i++) {
                y=triple.apply(y);
                outside[i]+=(y>2);
                pairs[i]+=(y%4==3);
                if(sample) assert(y==direct(n,t+3*i+3));
            }
        }
        std::cout<<t<<'\t'<<M<<'\t'<<odd<<'\t'<<pair<<'\t'<<ones<<'\t'<<twos;
        for (int i=0;i<8;i++) std::cout<<'\t'<<outside[i]<<'\t'<<pairs[i];
        std::cout<<std::endl;
    }
}

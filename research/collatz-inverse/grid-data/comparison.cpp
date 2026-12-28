// ChatGPT (OpenAI), 28 December 2026. Thanks to ZzxsA.
// g++ -O3 -std=c++17 -fopenmp comparison.cpp -o comparison
// OMP_NUM_THREADS=4 ./comparison > comparison.tsv
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <limits>
#ifdef NDEBUG
#error "Use assertions"
#endif
using U=std::uint64_t;
using Wide=unsigned __int128;
constexpr int bits=12, N=1<<bits;
constexpr U guard=U(1)<<56;
struct Jump { std::uint32_t a,b; };
Wide one(Wide x,int q){return (x&1)?(3*x+q)>>1:x>>1;}
struct Map {
    Jump table[N];
    int q;
    explicit Map(int c):q(c) {
        for(int r=0;r<N;++r) {
            U x=r,m=1;
            for(int j=0;j<bits;++j) {
                if(x&1)m*=3;
                x=one(x,q);
            }
            assert(m<(U(1)<<32) && x<(U(1)<<32));
            table[r]={std::uint32_t(m),std::uint32_t(x)};
        }
    }
    U size(int t)const {
        assert(t>=12 && t<=144 && t%bits==0);
        Wide den=1;
        for(int i=0;i<t/2;++i)den*=3;
        assert(den>U(q) && den<(Wide(1)<<115));
        Wide rem=q;
        U out=0;
        for(int i=0;i<t;++i) {
            rem*=2;
            out=2*out+(rem>=den);
            if(rem>=den)rem-=den;
            assert(out<(U(1)<<36));
        }
        return out;
    }
    Wide wide_tail(U n,int t)const {
        Wide x=n;
        // For all tested starts (x+53)*(3/2)^144 < 2^122.
        for(int j=0;j<t;j+=bits) {
            Jump a=table[x&(N-1)];
            x=(x>>bits)*a.a+a.b;
        }
        return x;
    }
    Wide go(U x,int t)const {
        for(int j=0;j<t;j+=bits) {
            // A 12-step block increases x+53 by at most (3/2)^12 < 130.
            if(x>=guard)return wide_tail(x,t-j);
            Jump a=table[x&(N-1)];
            x=(x>>bits)*a.a+a.b;
        }
        return x;
    }
};
int main(int argc,char**argv) {
    int high=argc>1?std::stoi(argv[1]):144;
    int low=argc>2?std::stoi(argv[2]):12;
    assert(low>=12 && low<=high && high<=144 && high%12==0 && low%12==0);
    Map a(1),b(53);
    U r=103;
    std::vector<int> cycle(65536,0);
    for(int j=0;j<29;++j) {
        assert(r<cycle.size() && !cycle[r] && r%53);
        cycle[r]=1;
        r=one(r,53);
    }
    assert(r==103);
    std::cout<<"t\tB1\todd1\tpair1\tin12\tgrid\todd53\tpair53\tin103\tpair_in103"<<std::endl;
    for(int t=low;t<=high;t+=12) {
        U end=b.size(t),count=a.size(t);
        assert(end/53==count);
        U o=0,p=0,c=0,h=0,k=0,d=0,dp=0,mults=0;
#pragma omp parallel for schedule(static) reduction(+:o,p,c,h,k,d,dp,mults)
        for(U x=1;x<=end;++x) {
            Wide y=b.go(x,t);
            if(x%53==0) {
                Wide z=a.go(x/53,t);
                assert(y==53*z);
                ++mults;
                o+=z&1; p+=((z&3)==3); c+=(z==1 || z==2);
            } else {
                h+=y&1; k+=((y&3)==3);
                bool member=y<cycle.size() && cycle[U(y)];
                d+=member; dp+=member && (y&3)==3;
            }
            if(x<10000 || (x&1048575)==0 || x==end) {
                Wide w=x;
                for(int j=0;j<t;++j)w=one(w,53);
                assert(y==w);
            }
        }
        assert(mults==count && p<=o && k<=h && dp<=d && dp<=k);
        std::cout<<t<<'\t'<<count<<'\t'<<o<<'\t'<<p<<'\t'<<c<<'\t'
                 <<end-count<<'\t'<<h<<'\t'<<k<<'\t'<<d<<'\t'<<dp<<std::endl;
    }
}


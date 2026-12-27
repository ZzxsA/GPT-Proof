// Independent upper computation grouping the two possible gap parities.
// g++ -O3 -std=c++17 -fopenmp upper.cpp -o upper
// ./upper 18 > upper.tsv    (reserve at least 13 GiB for depth 18)
#include <cstdint>
#include <vector>
#include <iostream>
#include <algorithm>
#include <stdexcept>
using V=std::vector<std::uint64_t>;
using U=std::uint64_t;
constexpr U unit=1000000000000ULL;
int pw(int e) {
    int p=1;
    for (int i=0;i<e;++i) p*=3;
    return p;
}
int limit(int i) {
    int a=0;
    for (int k=pw(i)-1;k>0;k/=2) ++a;
    return a;
}
// Index each row by its distance t below the unrestricted-clock row.
// At a fixed t the children use t (gap one) or t-1 (gap two).
void certify(int n) {
    std::vector<V> now(n+1), before(n+1);
    now[0]=V(1,unit);
    before[0]=now[0];
    auto depth=[&](int l){return limit(n)-l-limit(n-l);};
    // Top rows. Multiplication by four has one cycle in each nonzero
    // residue class mod three. Travel backwards, starting at an upper bound.
    for (int l=1;l<=n;++l) {
        int m=pw(l), a=m/3;
        V& row=now[l];
        row.resize(m);
        for(int seed=1;seed<=2;++seed) {
            int z=seed;
            U carry=unit<<l;
            for(int k=-55;k<a;++k) {
                // w is the inverse image of z under multiplication by 4.
                int w=(z+((4-(z%4)*(m%4)%4)%4)*m)/4;
                U term=seed==2?6*now[l-1][((2*w-1)/3)%a]:
                                  3*now[l-1][((4*w-1)/3)%a];
                carry=(carry+term+3)/4;
                if(k>=0) row[w]=carry;
                z=w;
            }
        }
        before[l]=row;
    }
    for (int t=1;t<=depth(n);++t) {
        for (int l=1;l<=n;++l) {
            if(t>depth(l))continue;
            int m=pw(l),a=m/3;
            V out(m);
            const V& two=t-1==depth(l-1)&&t>depth(l-1)?now[l-1]:before[l-1];
            bool one_ok=t<=depth(l-1);
            if(t-1>depth(l-1))throw std::logic_error("level");
            #pragma omp parallel for schedule(static) num_threads(3)
            for(int i=0;i<a;++i){
                int z=3*i+1,y=z+1;
                U u=3*two[(4*i+1)%a];
                U v=one_ok?6*now[l-1][(2*i+1)%a]:0;
                out[z]=(before[l][(4*z)%m]+u+3)/4;
                out[y]=(before[l][(4*y)%m]+v+3)/4;
            }
            before[l].swap(now[l]);
            now[l].swap(out);
        }
    }
    int z=0;
    U hi=0,next=0;
    for(int x=0;x<int(now[n].size());++x) {
        U h=now[n][x];
        if(h>hi){ next=hi;hi=h;z=x; }
        else next=std::max(next,h);
    }
    U tol=U(1)<<(n+1);
    if(hi<=tol || hi-next<=tol)throw std::logic_error("max not isolated");
    std::cout<<n<<"\t"<<z<<"\t"<<hi-tol<<"\t"<<hi<<"\t"<<next<<std::endl;
}
int main(int argc,char** argv) {
    int n=argc>1?std::stoi(argv[1]):12;
    if(n<1||n>18)throw std::invalid_argument("depth 1..18");
    std::cout<<"depth\twitness\tlower_trillionths\tupper_trillionths\trunner_up_upper"<<std::endl;
    for(int i=1;i<=n;++i)certify(i);
}

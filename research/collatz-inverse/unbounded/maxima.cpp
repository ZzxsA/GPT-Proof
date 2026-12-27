// Certified lower approximations to M_n in units of 2^-43.
// g++ -std=c++17 -O3 -fopenmp maxima.cpp -o maxima
// ./maxima 18 > maxima.tsv    (about 11 GiB, use 13 for a small run)
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Word = std::uint64_t;
using Row = std::vector<Word>;
using Table = std::vector<Row>;
constexpr Word S = Word(1) << 43;

int power3(int n) {
    int x = 1;
    while (n-- > 0) x *= 3;
    return x;
}
int floor_clock(int i) {
    // Smallest legal total, with the convention zero at the root.
    int p = power3(i), s = 0;
    while ((Word(1) << s) < Word(p)) ++s;
    return s;
}
int code(int z) { return z-1-z/3; } // only for units 1,2,4,5,...
int residue(int a) { return a+1+a/2; }

void compute(int n) {
    int lower = floor_clock(n);
    Table child(1, Row(1,S));
    for (int i=n-1; i>=0; --i) {
        int l=n-i, m=power3(l), units=2*(m/3);
        int lo=floor_clock(i), hi=floor_clock(n)-l;
        if (lo>hi || lower>hi+1) throw std::logic_error("clock");
        // child.back() is the unrestricted count. Any extra total
        // above the last stored level leads to this same row.
        auto value = [&](int s, int y)->Word {
            if (s<lower) return 0;
            if (l==1) return S;
            if (y%3==0) return 0;
            return child[std::min(int(child.size())-1,s-lower)][code(y)];
        };
        Table here(i==0 ? 1 : hi-lo+1);
        here.back().resize(units);
        Row &top=here.back();
        // Traverse powers of 1/2 mod 3^l. A 96-step warm-up
        // makes the error of an uninitialized tail < 1 grid unit.
        Word prev=0;
        int x=1;
        for (int k=-96; k<units; ++k) {
            Word odd=x%3==1 ? value(hi+1,(x-1)/3) : 0;
            prev=(prev+3*odd)/2;
            x=(x+(x%2)*m)/2;
            if (k>=0) top[code(x)]=prev;
        }
        Row scratch;
        for (int s=hi-1; s>=lo; --s) {
            Row &out = i==0 ? scratch : here[s-lo];
            Row const &next = i==0 ? top : here[s+1-lo];
            out.resize(units);
            #pragma omp parallel for schedule(static) num_threads(3)
            for (int h=0; h<units; ++h) {
                int z=residue(h);
                int t=2*z;
                if (t>=m) t-=m;
                Word odd=t%3==1 ? value(s+1,(t-1)/3) : 0;
                out[h]=(next[code(t)]+3*odd)/2;
            }
            if (i==0) top.swap(scratch);
        }
        child.swap(here);
        lower=lo;
    }
    const Row &roots=child.front();
    int best=int(std::max_element(roots.begin(),roots.end())-roots.begin());
    Word raw=roots[best], slack=Word(1)<<(n+1);
    Word contenders=0;
    for (Word v:roots) if (v+slack>=raw) ++contenders;
    std::cout << n << "\t" << residue(best) << "\t" << raw << "\t"
              << raw+slack << "\t" << contenders << std::endl;
}
int main(int argc,char** argv) {
    int n=argc>=2 ? std::stoi(argv[1]) : 12;
    if (n<1 || n>18) throw std::invalid_argument("use a maximum depth in 1..18");
    std::cout << "depth\twitness\tlower_units\tupper_units\tcontenders\n";
    for (int j=1; j<=n; ++j) compute(j);
}

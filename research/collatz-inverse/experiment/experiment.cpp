// Finite experiment accompanying "The odd count at the critical Collatz time".
// ChatGPT (OpenAI), 27 December 2026. Thanks to ZzxsA.
// Build with g++ -std=c++17 -O3 experiment.cpp -lgmp -o experiment
// Usage: ./experiment EVEN_TIME DRAWS (prints tab-separated integers).
// Two independent batches per design are drawn from uniform proposals.
// U is uniform on 1..floor((4/3)^(t/2)). H is a uniform proposal on
// [X,4X/3) with each observation weighted by round(2^32 * X/x).
// Each row: t, design, batch, odd count, total draws in bin, weight,
// weight squared divided by 2^32, odd, residue 3 mod 4, state 1 or 2.
// Last three fields are weighted. All orbits use exact integers.
#include <gmp.h>
#include <array>
#include <cstdint>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using u64=uint64_t;
constexpr unsigned bits=16, mask=(1<<bits)-1;
struct Step { unsigned long mult,add; unsigned count; };
Step jump[mask+1];
struct Bin { u64 n=0, w=0, sq=0, odd=0, both=0, cycle=0; };

unsigned run(mpz_t x, unsigned t) {
    unsigned j=0;
    for (;t>=bits;t-=bits) {
        if(mpz_cmp_ui(x,2)<=0) {
            j+=t/2;
            if (t%2) {
                j+=mpz_odd_p(x);
                mpz_set_ui(x,3-mpz_get_ui(x));
            }
            return j;
        }
        const auto &a=jump[mpz_get_ui(x)&mask];
        j+=a.count;
        mpz_fdiv_q_2exp(x,x,bits);
        mpz_mul_ui(x,x,a.mult);
        mpz_add_ui(x,x,a.add);
    }
    for (;t;t--) {
        if(mpz_odd_p(x)){
            ++j;
            mpz_mul_ui(x,x,3);
            mpz_add_ui(x,x,1);
        }
        mpz_fdiv_q_2exp(x,x,1);
    }
    return j;
}

int main(int argc,char**argv){
    if (argc!=3) return 2;
    int t=std::atoi(argv[1]), draws=std::atoi(argv[2]);
    if (t<=0 || t%2 || draws<=0 || draws>1000000000) return 2;
    for (unsigned w=0;w<=mask;w++) {
        u64 y=w, a=1, j=0;
        for (unsigned i=0;i<bits;i++) {
            if(y&1) { y=3*y+1; a*=3; j++; }
            y>>=1;
        }
        jump[w]={a,y,(unsigned)j};
    }
    mpz_t top,bot,X,left,size,x,test;
    mpz_inits(top,bot,X,left,size,x,test,nullptr);
    for(unsigned w=1;w<=65536;w++) {
        mpz_set_ui(x,w);
        u64 y=w; unsigned j=0, d=32+(w%47);
        for(unsigned i=0;i<d;i++) {
            if(y&1){y=3*y+1;j++;}
            y>>=1;
        }
        unsigned actual=run(x,d);
        assert(actual==j && mpz_cmp_ui(x,y)==0);
    }
    mpz_set_ui(top,1); mpz_mul_2exp(top,top,t);
    mpz_ui_pow_ui(bot,3,t/2); mpz_fdiv_q(X,top,bot);
    long ex=0;
    double xf=mpz_get_d_2exp(&ex,X);
    gmp_randstate_t rng;
    gmp_randinit_mt(rng);
    for(int mode=0;mode<=1;mode++){
        if(mode==0){
            mpz_set_ui(left,1);
            mpz_set(size,X);
        } else {
            mpz_add_ui(left,X,1);
            mpz_mul_ui(test,top,4);
            mpz_mul_ui(size,bot,3);
            mpz_cdiv_q(size,test,size);
            mpz_sub(size,size,left);
        }
        if(mpz_sgn(size)<=0) return 3;
        for (int batch=0;batch<2;batch++) {
            gmp_randseed_ui(rng,2026122700UL+8UL*t+2UL*mode+batch);
            std::vector<Bin> out(t+1);
            for(int sample=0;sample<draws;sample++){
                mpz_urandomm(x,rng,size);
                mpz_add(x,x,left);
                u64 w=1ULL<<32;
                if(mode){
                    long e;
                    double f=mpz_get_d_2exp(&e,x);
                    w=std::llround(std::ldexp(xf/f,ex-e+32));
                }
                unsigned j=run(x,t);
                auto &z=out[j];
                ++z.n; z.w+=w;
                z.sq+=u64(((__uint128_t)w*w+(1ULL<<31))>>32);
                unsigned m=mpz_get_ui(x)&3;
                if(m&1) z.odd+=w;
                if(m==3) z.both+=w;
                if(mpz_cmp_ui(x,2)<=0) z.cycle+=w;
            }
            for(int j=0;j<=t;j++){
                const auto &z=out[j];
                if(z.n) std::printf("%d\t%c\t%d\t%d\t%lu\t%lu\t%lu\t%lu\t%lu\t%lu\n",
                        t,mode?'H':'U',batch,j,z.n,z.w,z.sq,z.odd,z.both,z.cycle);
            }
            std::fflush(stdout);
        }
    }
    gmp_randclear(rng);
    mpz_clears(top,bot,X,left,size,x,test,nullptr);
}

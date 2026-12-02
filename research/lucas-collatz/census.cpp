#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using cpp_int = mpz_class;
using U = std::uint64_t;
using Wide = __uint128_t;

cpp_int expand(const cpp_int& j) {
    cpp_int t = 5*j+2;
    return (sqrt(cpp_int(5*t*t))+5*j)/10;
}

cpp_int large_step(const cpp_int& x) {
    cpp_int p = (sqrt(cpp_int(5*x*x))-x)/2;
    if (expand(p)==x) return p;
    if (expand(p+1)==x) return p+1;
    return 2*x;
}

// The constants are the exact floors of 2^64 times (sqrt(5)-1)/2 and 1/sqrt(5).
// Both products below fit 128 bits. A crossing of a rounding boundary uses isqrt.
U affine_floor(U x, bool offset) {
    constexpr U alpha = 11400714819323198485ULL;
    constexpr U shift = 8249634742471189717ULL;
    Wide lower = Wide(alpha)*x+(offset ? shift : 0);
    U floor = U(lower>>64);
    if ((lower+x+unsigned(offset))>>64 == floor) return floor;
    cpp_int v=x;
    if (offset) return cpp_int(expand(v)-v).get_ui();
    return cpp_int((sqrt(cpp_int(5*v*v))-v)/2).get_ui();
}

Wide step(U x) {
    U p = affine_floor(x,false);
    for (U j : {p,p+1})
        if (Wide(j)+affine_floor(j,true)==x) return j;
    return Wide(2)*x;
}

unsigned cycle(U seed) {
    U x=seed;
    unsigned n=0;
    do {
        Wide y=step(x);
        if (y>std::numeric_limits<U>::max() || ++n>1000)
            throw std::runtime_error("anchor failed");
        x=U(y);
    } while (x!=seed);
    return n;
}

int main(int argc,char** argv) {
    U cap=argc>1 ? std::stoull(argv[1]) : 10000000;
    if (cap<14 || cap>10000000000ULL) throw std::invalid_argument("cutoff");
    std::vector<U> reached(cap/64+1);
    auto mark=[&](U x){reached[x/64] |= U(1)<<(x%64);};
    auto known=[&](U x){return x<=cap && ((reached[x/64]>>(x%64))&1);};
    if (cycle(1)!=2 || cycle(14)!=122) throw std::runtime_error("wrong anchor period");
    mark(1);mark(14);
    std::vector<U> path;
    unsigned longest=0;
    U evaluated=0;
    for (U start=1;start<=cap;++start) {
        if (known(start)) continue;
        path.clear();
        U x=start;
        unsigned length=0;
        while (!known(x)) {
            if (++length>1000000 || x==0) throw std::runtime_error("unresolved orbit");
            if (x<=cap) path.push_back(x);
            Wide next=step(x);
            if (next>std::numeric_limits<U>::max()) {
                cpp_int big=cpp_int(x)*2;
                while (big>std::numeric_limits<U>::max()) {
                    if (++length>1000000) throw std::runtime_error("unresolved large orbit");
                    big=large_step(big);
                }
                x=big.get_ui();
            } else x=U(next);
        }
        for (U v:path) mark(v);
        longest=std::max(longest,length);
        evaluated+=length;
    }
    std::cout<<"all scaled inputs 1.."<<cap<<" reach the two verified cycles of lengths 2 and 122"
             <<"; "<<evaluated<<" transitions; longest uncached path "<<longest<<'\n';
}

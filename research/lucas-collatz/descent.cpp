#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <future>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

using Nat=std::uint64_t;
using Wide=__uint128_t;
constexpr Nat cutoff=Nat(1)<<56;

int compare_image(Nat j,Nat x) {
    // Compare floor(j/2 + sqrt(5)*(5*j+2)/10) with x.
    Wide t=5*Wide(j)+2;
    Wide radicand=5*t*t;
    if (10*Wide(x)<5*Wide(j)) return 1;
    Wide d=10*Wide(x)-5*Wide(j);
    if (radicand<d*d) return -1;
    if (radicand>=(d+10)*(d+10)) return 1;
    return 0;
}
Nat small_move(Nat x) {
    // The approximation only seeds the search. Both neighbors are decided exactly.
    Nat j=Nat(static_cast<long double>(x)*0.618033988749894848204586834365638L);
    int order=compare_image(j,x);
    while (order>0) order=compare_image(--j,x);
    while (order<0) order=compare_image(++j,x);
    return order==0 ? j : 2*x;
}
mpz_class image(const mpz_class& j) {
    mpz_class t=5*j+2;
    return (sqrt(mpz_class(5*t*t))+5*j)/10;
}
mpz_class large_move(const mpz_class& x) {
    mpz_class t=(sqrt(mpz_class(5*x*x))-x)/2;
    if (image(t)==x) return t;
    if (image(t+1)==x) return t+1;
    return 2*x;
}
struct Counts {
    Nat moves=0;
    Nat longest=0;
};
Counts verify(Nat first,Nat last) {
    Counts counts;
    for (Nat start=first;start<=last;++start) {
        Nat x=start,n=0;
        while (x>=start && x!=1 && x!=14) {
            if (x<=cutoff) {x=small_move(x);++n;}
            else {
                mpz_class big=x;
                do {
                    big=large_move(big);
                    if (++n>1000000) throw std::runtime_error("unresolved large orbit");
                } while (big>cutoff);
                x=big.get_ui();
            }
            if (n>1000000 || !x) throw std::runtime_error("unresolved orbit");
        }
        counts.moves+=n;
        counts.longest=std::max(counts.longest,n);
    }
    return counts;
}
int main(int argc,char** argv) {
    Nat cap=argc>1 ? std::stoull(argv[1]) : 1000000000ULL;
    int workers=argc>2 ? std::stoi(argv[2]) : 3;
    if (cap<14 || cap>10000000000ULL || workers<1 || workers>32)
        throw std::invalid_argument("range or worker count");
    for (auto [seed,period] : {std::pair<Nat,Nat>{1,2},{14,122}}) {
        auto x=seed;
        for (Nat i=1;i<=period;++i) {
            x=small_move(x);
            if ((x==seed)!=(i==period)) throw std::runtime_error("anchor period");
        }
    }
    std::vector<std::future<Counts>> tasks;
    for (int i=0;i<workers;++i)
        tasks.push_back(std::async(std::launch::async,verify,1+cap*i/workers,cap*(i+1)/workers));
    Counts total;
    for (auto& task:tasks) {
        Counts c=task.get();
        total.moves+=c.moves;
        total.longest=std::max(total.longest,c.longest);
    }
    std::cout<<"Every scaled input in 1.."<<cap<<" reaches 1, 14 or a smaller positive input. "
             <<total.moves<<" moves; maximum time to descent "<<total.longest<<".\n";
}

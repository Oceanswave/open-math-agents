// Nonnegative subset sums of distinct prime fourth powers up to N.
// For p >= 7, write p^4 = 240*w + 1. Table k records the attainable
// sums of w for exactly k primes. All bounds and operations are integer.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>

using U = std::uint64_t;
using Bits = std::vector<U>;
bool prime(U n) {
    for (U d = 2; d*d <= n; ++d) if (n%d == 0) return false;
    return n >= 2;
}
void add_shift(Bits& dest, const Bits& src, U by, U last) {
    if (src.empty() || by > last) return;
    const U word = by/64, offset = by%64;
    const U n = std::min<U>(src.size(), (last-by)/64+1);
    const U limit = last/64+1;
    dest.resize(std::max<U>(dest.size(),std::min<U>(limit,word+n+(offset!=0))));
    for (U j = 0; j < n; ++j) dest[j+word] |= src[j] << offset;
    if (offset) {
        const U extra = std::min<U>(n,limit-1-word);
        for (U j = 0; j < extra; ++j) dest[j+word+1] |= src[j] >> (64-offset);
    }
    if (dest.size()==limit && last%64!=63)
        dest.back() &= (U(1) << (last%64+1))-1;
}
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const U N = std::stoull(argv[1]);
    std::vector<U> weights;
    U sum = 0, max_k = 0;
    for (U p=7; p*p*p*p<=N; ++p) if (prime(p)) {
        U power=p*p*p*p;
        if(power%240!=1) return 3;
        weights.push_back((power-1)/240);
        sum+=power;
        if(sum<=N) ++max_k;
    }
    std::vector<Bits> dp(max_k+1);
    dp[0]={1};
    U seen=0;
    for (U w : weights) {
        ++seen;
        for (U k=std::min(seen,max_k); k>0; --k)
            add_shift(dp[k],dp[k-1],w,(N-k)/240);
        if(seen%10==0) std::cerr << "processed " << seen << "/" << weights.size() << "\n";
    }
    std::array<U,8> small{0,16,81,97,625,641,706,722};

    if(N<239) return 4;
    auto missing=[&](U r) {
        const U top=(N-r)/240;
        Bits values;
        for(U e:small) for(U k=0;k<=max_k;++k)
            if((e+k)%240==r) add_shift(values,dp[k],(e+k)/240,top);
        values.resize(top/64+1);
        for(U& w:values) w=~w;
        if(top%64<63) values.back()&=(U(1)<<(top%64+1))-1;
        return values;
    };
    std::cout<<"residue\tstart\tstop\tgained\tlost\n";
    for (unsigned r=1;r<240;++r) {
        if (!((r>=76 && r<=89)||(r>=145 && r<=153))) continue;
        auto prev=missing(r-1),cur=missing(r);
        auto cap=(N-r)/240+1;
        for (U off=0;off<cap;off+=U(1)<<24) {
            const U hi=std::min<U>(cap,off+(U(1)<<24));
            U gain=0,lost=0;
            for(U j=off/64;j<(hi+63)/64;++j) {
                U m=(j+1)*64<=hi?~U(0):(U(1)<<(hi%64))-1;
                gain+=std::popcount((prev[j]&~cur[j])&m);
                lost+=std::popcount((cur[j]&~prev[j])&m);
            }
            std::cout<<r<<'\t'<<off<<'\t'<<hi<<'\t'<<gain<<'\t'<<lost<<'\n';
        }
    }
}

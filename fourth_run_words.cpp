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
    auto size=[](const Bits& v){U s=0;for(auto w:v)s+=std::popcount(w);return s;};
    auto overlap=[](const Bits& a,const Bits& b) {
        U out=0;for(U i=0;i<std::min(a.size(),b.size());++i)out+=std::popcount(a[i]&b[i]);
        return out;
    };
    std::array<U,240> count{},adj{};
    Bits zero=missing(0);
    Bits successor=zero;
    // Column 239 at index j is followed by column zero at index j+1.
    for(U i=0;i<successor.size();++i)
        successor[i]=successor[i]>>1 | (i+1<successor.size()?successor[i+1]<<63:0);
    for(int r=239;r>=0;--r) {
        Bits current=r?missing(r):std::move(zero);
        count[r]=size(current);adj[r]=overlap(current,successor);
        successor=std::move(current);
    }
    std::cout<<"residue\tmissing\trun_starts\trun_ends\n";
    for(int r=0;r<240;++r)std::cout<<r<<'\t'<<count[r]<<'\t'<<count[r]-adj[(r+239)%240]<<'\t'<<count[r]-adj[r]<<'\n';
}

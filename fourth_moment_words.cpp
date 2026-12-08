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
    std::array<U,4> groups{};
    std::ofstream splits("moment-reference-chunks.tsv");
    std::ofstream moments("moment-reference-values.tsv");
    std::ofstream kinds("moment-reference-runs.tsv");
    for(U r=0; r<240 && r<=N; ++r) {
        Bits reachable;
        U last=(N-r)/240;
        for (U e : small) for (U k=0;k<=max_k;++k)
            if((k+e)%240==r) add_shift(reachable,dp[k],(k+e)/240,last);
        const U bitsPerChunk=U(1)<<20, wordsPerChunk=bitsPerChunk/64;
        char previousType='?';
        U runStart=0,number=(last+bitsPerChunk)/bitsPerChunk;
        for(U t=0;t<number;++t) {
            U ones=0;
            const U width=std::min(bitsPerChunk,last-t*bitsPerChunk+1);
            for(U i=t*wordsPerChunk;i<std::min<U>(reachable.size(),(t+1)*wordsPerChunk);++i)
                ones+=std::popcount(reachable[i]);
            splits<<r<<"\t"<<t<<"\t"<<width<<"\t"<<width-ones<<"\n";
            char kind=ones==width?'F':ones==0?'Z':'M';
            if(t && kind!=previousType) {
                kinds<<r<<"\t"<<runStart<<"\t"<<t-1<<"\t"<<previousType<<"\n";
                runStart=t;
            }
            previousType=kind;
        }
        kinds<<r<<"\t"<<runStart<<"\t"<<number-1<<"\t"<<previousType<<"\n";
        U missing=last+1;
        for (U word:reachable) missing-=std::popcount(word);
        // Subtract the first moment of represented indices from the complete column.
        std::array<U,256> bytecount{}, byteweight{};
        for (unsigned w=1;w<256;++w) {
            bytecount[w]=bytecount[w>>1]+(w&1);
            byteweight[w]=byteweight[w>>1]+bytecount[w>>1];
        }
        U absentIndex=last*(last+1)/2;
        for (U i=0;i<reachable.size();++i) {
            U w=reachable[i];
            if (!w) continue;
            if(w==~U(0)) {
                absentIndex-=4096*i+2016;
                continue;
            }
            for(unsigned j=0;w;++j,w>>=8) {
                const unsigned byte=w&255;
                absentIndex-=(64*i+8*j)*bytecount[byte]+byteweight[byte];
            }
        }
        moments<<r<<"\t"<<missing<<"\t"<<absentIndex<<"\n";
        // 0 is reachable by the empty subset so contributes no exception.
        unsigned group=(r>=68 && r<=80)||(r>=213 && r<=225)?1:
            (r>=81 && r<=89)||r==153||(r>=226 && r<=234)?2:(r>=145 && r<=152)?3:0;
        groups[group]+=missing;
        std::cout<<"residue "<<r<<" "<<missing<<"\n";
    }
    U total=0;
    for(auto x:groups) {std::cout<<"group "<<x<<"\n"; total+=x;}
    std::cout<<"missing "<<total<<"\n";
}

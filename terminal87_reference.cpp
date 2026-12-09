// Recompute all thirteen terminal residue progressions using one full quotient bitset.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>

using Nat = unsigned long;
constexpr Nat start = 1330644130;
constexpr Nat limit = 1417710524;
constexpr Nat top = 240*(limit-1)+87;
bool prime(Nat p) {
    for (Nat d=2; d*d<=p; ++d) if (p%d==0) return false;
    return p>=2;
}
// Bit u in row i represents the i-element sum with quotient base[i]+u.
mpz_class attainable(const std::vector<Nat>& weights, Nat target, Nat width) {
    std::vector<mpz_class> rows(target+1);
    rows[0] = 1;
    mpz_class step;
    for (Nat j=1; j<weights.size(); ++j) {
        for (Nat i=std::min(j,target); i>0; --i) {
            const Nat shift=weights[j]-weights[i];
            if (shift>=width) continue;
            mpz_fdiv_r_2exp(step.get_mpz_t(),rows[i-1].get_mpz_t(),width-shift);
            mpz_mul_2exp(step.get_mpz_t(),step.get_mpz_t(),shift);
            rows[i] |= step;
        }
    }
    return rows.back();
}
int main() {
    std::vector<Nat> weights{0}, base{0};
    for (Nat p=7; p*p*p*p<=top; ++p) if (prime(p)) {
        const Nat v=p*p*p*p;
        if (v%240!=1) return 2;
        weights.push_back(v/240);
        base.push_back(base.back()+v/240);
    }
    mpz_class covered=0;
    for (Nat small:std::array<Nat,8>{0,16,81,97,625,641,706,722}) {
        for (Nat k=0;k<base.size();++k) {
            if ((small+k)%240!=87) continue;
            const Nat offset=(small+k)/240+base[k];
            if (offset>=limit) continue;
            auto bits=attainable(weights,k,limit-offset);
            covered |= bits<<offset;
            std::cout<<"small sum "<<small<<", large-prime count "<<k<<"\n"<<std::flush;
        }
    }
    const std::array<Nat,13> expected = {6626818, 6655156, 6682928, 6675041, 6628461, 6646449, 6666680, 6648610, 6613487, 6597485, 6629343, 6665725, 6663529};
    std::array<Nat,13> counts{};
    for (Nat k=start; k<limit; ++k) {
        if (mpz_tstbit(covered.get_mpz_t(),k)) ++counts[(k-start)%13];
    }
    for (Nat j=0; j<counts.size(); ++j)
        std::cout << j << " " << counts[j] << "\n";
    const Nat hits = std::accumulate(counts.begin(), counts.end(), 0UL);
    std::cout << hits << " represented, " << limit-start-hits << " missing\n";
    return counts == expected && hits == 86399712 ? 0 : 1;
}

// Recompute the finite table for OEIS A121571. Each row is normalized by
// the minimum possible sum for its cardinality. GMP supplies all bit shifts.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Nat = unsigned long;
constexpr Nat limit = 340250525752UL;
constexpr Nat chunk = 1048576;

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: fourth-sums limit run-columns.tsv\n";
        return 2;
    }
    const Nat n = std::stoul(argv[1]);
    if (n > limit) throw std::runtime_error("limit exceeds verified range");
    std::ofstream output(argv[2]);
    output.exceptions(std::ios::badbit | std::ios::failbit);
    std::vector<bool> prime(769, true);
    for (Nat p = 2; p * p < prime.size(); ++p)
        if (prime[p])
            for (Nat j = p * p; j < prime.size(); j += p) prime[j] = false;
    std::vector<Nat> weight(1, 0), base(1, 0);
    for (Nat p = 7; p < prime.size(); ++p) {
        Nat fourth = p * p * p * p;
        if (prime[p] && fourth <= n) {
            if (fourth % 240 != 1) throw std::runtime_error("unexpected residue");
            weight.push_back(fourth / 240);
        }
    }
    for (Nat k = 1; k < weight.size(); ++k) {
        Nat minimum = base.back() + weight[k];
        if (240 * minimum + k > n) break;
        base.push_back(minimum);
    }
    std::vector<mpz_class> table(base.size());
    table[0] = 1;
    mpz_class shifted;
    for (Nat j = 1; j < weight.size(); ++j) {
        for (Nat k = std::min(j, base.size() - 1); k > 0; --k) {
            // base[k] = base[k-1] + weight[k].
            const Nat shift = weight[j] - weight[k];
            const Nat length = (n - k) / 240 - base[k] + 1;
            if (shift >= length) continue;
            mpz_fdiv_r_2exp(shifted.get_mpz_t(), table[k-1].get_mpz_t(), length - shift);
            mpz_mul_2exp(shifted.get_mpz_t(), shifted.get_mpz_t(), shift);
            mpz_ior(table[k].get_mpz_t(), table[k].get_mpz_t(), shifted.get_mpz_t());
        }
    }
    auto missingColumn = [&](Nat r) -> mpz_class {
        if (r > n) return 0;
        const Nat length = (n-r)/240+1;
        mpz_class represented = 0;
        for (Nat mask = 0; mask < 8; ++mask) {
            Nat small = (mask & 1 ? 16 : 0) + (mask & 2 ? 81 : 0) + (mask & 4 ? 625 : 0);
            for (Nat k = 0; k < base.size(); ++k) {
                if ((small + k) % 240 != r) continue;
                Nat start = base[k] + (small + k) / 240;
                if (start >= length) continue;
                mpz_fdiv_r_2exp(shifted.get_mpz_t(), table[k].get_mpz_t(), length-start);
                mpz_mul_2exp(shifted.get_mpz_t(), shifted.get_mpz_t(), start);
                represented |= shifted;
            }
        }
        mpz_class missing;
        mpz_com(missing.get_mpz_t(), represented.get_mpz_t());
        mpz_fdiv_r_2exp(missing.get_mpz_t(), missing.get_mpz_t(), length);
        return missing;
    };
    output << "residue\tmissing\trun_starts\trun_ends\n";
    Nat absentTotal=0, startTotal=0, endTotal=0;
    auto column = missingColumn(0);
    mpz_class predecessor=missingColumn(239)*2;
    mpz_class first=column;
    for (Nat r=0;r<240 && r<=n;++r) {
        mpz_class successor = r<239 ? missingColumn(r+1) : mpz_class(first/2);
        mpz_class starts=column & ~predecessor;
        mpz_class ends=column & ~successor;
        Nat count=mpz_popcount(column.get_mpz_t());
        Nat begins=mpz_popcount(starts.get_mpz_t()), finishes=mpz_popcount(ends.get_mpz_t());
        output<<r<<'\t'<<count<<'\t'<<begins<<'\t'<<finishes<<'\n';
        absentTotal+=count;startTotal+=begins;endTotal+=finishes;
        predecessor=std::move(column);
        column=std::move(successor);
    }
    if(startTotal!=endTotal) throw std::runtime_error("unpaired endpoints");
    std::cout<<"missing "<<absentTotal<<" runs "<<startTotal<<"\n";
}

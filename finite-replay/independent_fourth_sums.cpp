// Recompute the finite table for OEIS A121571. Each row is normalized by
// the minimum possible sum for its cardinality. GMP supplies all bit shifts.
#include <gmpxx.h>
#include <algorithm>
#include <array>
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
        std::cerr << "Usage: fourth-sums limit chunk-counts.tsv\n";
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
    Nat total = 0;
    std::vector<Nat> largest;
    for (Nat r = 0; r < 240 && r <= n; ++r) {
        const Nat length = (n - r) / 240 + 1;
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
        total += mpz_popcount(missing.get_mpz_t());
        for (Nat offset = 0; offset < length; offset += chunk) {
            Nat width = std::min(chunk, length-offset);
            Nat first = offset / GMP_NUMB_BITS;
            static_assert(chunk % GMP_NUMB_BITS == 0);
            Nat count = 0;
            if (first < mpz_size(missing.get_mpz_t())) {
                Nat limbs = std::min(mpz_size(missing.get_mpz_t()) - first,
                                     (width + GMP_NUMB_BITS - 1) / GMP_NUMB_BITS);
                count = mpn_popcount(mpz_limbs_read(missing.get_mpz_t()) + first, limbs);
            }
            output << r << '\t' << offset / chunk << '\t' << width << '\t' << count << '\n';
        }
        for (Nat k = 0; k < 16 && missing != 0; ++k) {
            Nat high = mpz_sizeinbase(missing.get_mpz_t(), 2) - 1;
            largest.push_back(240 * high + r);
            mpz_clrbit(missing.get_mpz_t(), high);
        }
    }
    std::sort(largest.rbegin(), largest.rend());
    std::cout << "missing " << total << "\nlargest";
    for (Nat i=0; i<std::min<Nat>(16, largest.size()); ++i) std::cout << ' ' << largest[i];
    std::cout << '\n';
}


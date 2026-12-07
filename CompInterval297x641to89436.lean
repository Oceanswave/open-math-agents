import ComplementBand641x297
import ComplementBand641x1321
import ComplementBand641x2345
import ComplementBand641x3369
import ComplementBand641x4393
import ComplementBand641x5417
import ComplementBand641x6441
import ComplementBand641x7465
import ComplementBand641x8489
import ComplementBand641x9513
import ComplementBand641x10537
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through641to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2377≤q) (hi : q<89441) : ExcludesPrime (641*q) := by
  by_cases l2377 : q<10569
  · exact exclusion641x297 prime mod (by omega) l2377
  by_cases l10569 : q<18761
  · exact exclusion641x1321 prime mod (by omega) l10569
  by_cases l18761 : q<26953
  · exact exclusion641x2345 prime mod (by omega) l18761
  by_cases l26953 : q<35145
  · exact exclusion641x3369 prime mod (by omega) l26953
  by_cases l35145 : q<43337
  · exact exclusion641x4393 prime mod (by omega) l35145
  by_cases l43337 : q<51529
  · exact exclusion641x5417 prime mod (by omega) l43337
  by_cases l51529 : q<59721
  · exact exclusion641x6441 prime mod (by omega) l51529
  by_cases l59721 : q<67913
  · exact exclusion641x7465 prime mod (by omega) l59721
  by_cases l67913 : q<76105
  · exact exclusion641x8489 prime mod (by omega) l67913
  by_cases l76105 : q<84297
  · exact exclusion641x9513 prime mod (by omega) l76105
  exact exclusion641x10537 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

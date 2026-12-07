import ComplementBand617x308
import ComplementBand617x1332
import ComplementBand617x2356
import ComplementBand617x3380
import ComplementBand617x4404
import ComplementBand617x5428
import ComplementBand617x6452
import ComplementBand617x7476
import ComplementBand617x8500
import ComplementBand617x9524
import ComplementBand617x10548
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through617to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2465≤q) (hi : q<89441) : ExcludesPrime (617*q) := by
  by_cases l2465 : q<10657
  · exact exclusion617x308 prime mod (by omega) l2465
  by_cases l10657 : q<18849
  · exact exclusion617x1332 prime mod (by omega) l10657
  by_cases l18849 : q<27041
  · exact exclusion617x2356 prime mod (by omega) l18849
  by_cases l27041 : q<35233
  · exact exclusion617x3380 prime mod (by omega) l27041
  by_cases l35233 : q<43425
  · exact exclusion617x4404 prime mod (by omega) l35233
  by_cases l43425 : q<51617
  · exact exclusion617x5428 prime mod (by omega) l43425
  by_cases l51617 : q<59809
  · exact exclusion617x6452 prime mod (by omega) l51617
  by_cases l59809 : q<68001
  · exact exclusion617x7476 prime mod (by omega) l59809
  by_cases l68001 : q<76193
  · exact exclusion617x8500 prime mod (by omega) l68001
  by_cases l76193 : q<84385
  · exact exclusion617x9524 prime mod (by omega) l76193
  exact exclusion617x10548 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

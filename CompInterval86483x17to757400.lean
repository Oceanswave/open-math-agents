import ComplementBand17x86483
import ComplementBand17x87507
import ComplementBand17x88531
import ComplementBand17x89555
import ComplementBand17x90579
import ComplementBand17x91603
import ComplementBand17x92627
import ComplementBand17x93651
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to757400 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 691865≤q) (hi : q<757401) : ExcludesPrime (17*q) := by
  by_cases l691865 : q<700057
  · exact exclusion17x86483 prime mod (by omega) l691865
  by_cases l700057 : q<708249
  · exact exclusion17x87507 prime mod (by omega) l700057
  by_cases l708249 : q<716441
  · exact exclusion17x88531 prime mod (by omega) l708249
  by_cases l716441 : q<724633
  · exact exclusion17x89555 prime mod (by omega) l716441
  by_cases l724633 : q<732825
  · exact exclusion17x90579 prime mod (by omega) l724633
  by_cases l732825 : q<741017
  · exact exclusion17x91603 prime mod (by omega) l732825
  by_cases l741017 : q<749209
  · exact exclusion17x92627 prime mod (by omega) l741017
  exact exclusion17x93651 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

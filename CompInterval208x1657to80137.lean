import ComplementBand1657x208
import ComplementBand1657x1232
import ComplementBand1657x2256
import ComplementBand1657x3280
import ComplementBand1657x4304
import ComplementBand1657x5328
import ComplementBand1657x6352
import ComplementBand1657x7376
import ComplementBand1657x8400
import ComplementBand1657x9424
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1657to80137 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1665≤q) (hi : q<80145) : ExcludesPrime (1657*q) := by
  by_cases l1665 : q<9857
  · exact exclusion1657x208 prime mod (by omega) l1665
  by_cases l9857 : q<18049
  · exact exclusion1657x1232 prime mod (by omega) l9857
  by_cases l18049 : q<26241
  · exact exclusion1657x2256 prime mod (by omega) l18049
  by_cases l26241 : q<34433
  · exact exclusion1657x3280 prime mod (by omega) l26241
  by_cases l34433 : q<42625
  · exact exclusion1657x4304 prime mod (by omega) l34433
  by_cases l42625 : q<50817
  · exact exclusion1657x5328 prime mod (by omega) l42625
  by_cases l50817 : q<59009
  · exact exclusion1657x6352 prime mod (by omega) l50817
  by_cases l59009 : q<67201
  · exact exclusion1657x7376 prime mod (by omega) l59009
  by_cases l67201 : q<75393
  · exact exclusion1657x8400 prime mod (by omega) l67201
  exact exclusion1657x9424 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

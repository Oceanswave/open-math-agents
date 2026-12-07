import ComplementBand41x81228
import ComplementBand41x82252
import ComplementBand41x83276
import ComplementBand41x84300
import ComplementBand41x85324
import ComplementBand41x86348
import ComplementBand41x87372
import ComplementBand41x88396
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to715360 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 649825≤q) (hi : q<715361) : ExcludesPrime (41*q) := by
  by_cases l649825 : q<658017
  · exact exclusion41x81228 prime mod (by omega) l649825
  by_cases l658017 : q<666209
  · exact exclusion41x82252 prime mod (by omega) l658017
  by_cases l666209 : q<674401
  · exact exclusion41x83276 prime mod (by omega) l666209
  by_cases l674401 : q<682593
  · exact exclusion41x84300 prime mod (by omega) l674401
  by_cases l682593 : q<690785
  · exact exclusion41x85324 prime mod (by omega) l682593
  by_cases l690785 : q<698977
  · exact exclusion41x86348 prime mod (by omega) l690785
  by_cases l698977 : q<707169
  · exact exclusion41x87372 prime mod (by omega) l698977
  exact exclusion41x88396 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

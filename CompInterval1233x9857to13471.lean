import ComplementBand9857x1233
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through9857to13471 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 9865≤q) (hi : q<13473) : ExcludesPrime (9857*q) := by
  exact exclusion9857x1233 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

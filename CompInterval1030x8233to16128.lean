import ComplementBand8233x1030
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8233to16128 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8241≤q) (hi : q<16129) : ExcludesPrime (8233*q) := by
  exact exclusion8233x1030 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

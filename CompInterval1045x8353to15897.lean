import ComplementBand8353x1045
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8353to15897 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8361≤q) (hi : q<15905) : ExcludesPrime (8353*q) := by
  exact exclusion8353x1045 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement

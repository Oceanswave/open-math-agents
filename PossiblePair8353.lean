import PairUse
import CompInterval1045x8353to15897
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8353 {d : ℕ} (h : Possible 8353 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8353*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8361≤d := by omega
  apply through8353to15897 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

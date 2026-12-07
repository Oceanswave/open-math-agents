import PairUse
import CompInterval660x5273to25182
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5273 {d : ℕ} (h : Possible 5273 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5273*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5281≤d := by omega
  apply through5273to25182 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

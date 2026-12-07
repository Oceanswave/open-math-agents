import PairUse
import CompInterval691x5521to24051
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5521 {d : ℕ} (h : Possible 5521 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5521*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5529≤d := by omega
  apply through5521to24051 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

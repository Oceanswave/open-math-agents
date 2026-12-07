import PairUse
import CompInterval1960x97to237470
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible97 {d : ℕ} (h : Possible 97 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (97*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 15681≤d := by omega
  apply through97to237470 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

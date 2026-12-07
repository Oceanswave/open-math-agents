import PairUse
import CompInterval582x4649to28562
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4649 {d : ℕ} (h : Possible 4649 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4649*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4657≤d := by omega
  apply through4649to28562 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

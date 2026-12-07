import PairUse
import CompInterval678x5417to24513
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5417 {d : ℕ} (h : Possible 5417 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5417*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5425≤d := by omega
  apply through5417to24513 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

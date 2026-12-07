import PairUse
import CompInterval655x5233to25375
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5233 {d : ℕ} (h : Possible 5233 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5233*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5241≤d := by omega
  apply through5233to25375 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

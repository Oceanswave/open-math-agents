import PairUse
import CompInterval663x5297to25068
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5297 {d : ℕ} (h : Possible 5297 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5297*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5305≤d := by omega
  apply through5297to25068 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

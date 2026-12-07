import PairUse
import CompInterval732x5849to22702
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5849 {d : ℕ} (h : Possible 5849 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5849*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5857≤d := by omega
  apply through5849to22702 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

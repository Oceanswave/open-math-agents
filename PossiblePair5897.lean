import PairUse
import CompInterval738x5897to22517
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5897 {d : ℕ} (h : Possible 5897 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5897*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5905≤d := by omega
  apply through5897to22517 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

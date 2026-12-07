import PairUse
import CompInterval250x761to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible761 {d : ℕ} (h : Possible 761 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (761*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2001≤d := by omega
  apply through761to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

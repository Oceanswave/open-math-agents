import PairUse
import CompInterval564x337to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible337 {d : ℕ} (h : Possible 337 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (337*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4513≤d := by omega
  apply through337to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

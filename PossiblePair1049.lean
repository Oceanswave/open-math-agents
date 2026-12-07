import PairUse
import CompInterval182x1049to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1049 {d : ℕ} (h : Possible 1049 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1049*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1457≤d := by omega
  apply through1049to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

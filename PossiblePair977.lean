import PairUse
import CompInterval195x977to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible977 {d : ℕ} (h : Possible 977 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (977*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1561≤d := by omega
  apply through977to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

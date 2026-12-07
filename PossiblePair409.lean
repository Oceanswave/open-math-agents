import PairUse
import CompInterval465x409to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible409 {d : ℕ} (h : Possible 409 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (409*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 3721≤d := by omega
  apply through409to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

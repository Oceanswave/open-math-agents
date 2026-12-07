import PairUse
import CompInterval816x233to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible233 {d : ℕ} (h : Possible 233 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (233*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6529≤d := by omega
  apply through233to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

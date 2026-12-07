import PairUse
import CompInterval189x1009to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1009 {d : ℕ} (h : Possible 1009 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1009*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1513≤d := by omega
  apply through1009to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

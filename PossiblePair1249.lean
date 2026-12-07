import PairUse
import CompInterval157x1249to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1249 {d : ℕ} (h : Possible 1249 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1249*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1257≤d := by omega
  apply through1249to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval184x1033to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1033 {d : ℕ} (h : Possible 1033 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1033*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1473≤d := by omega
  apply through1033to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

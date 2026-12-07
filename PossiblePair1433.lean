import PairUse
import CompInterval180x1433to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1433 {d : ℕ} (h : Possible 1433 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1433*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1441≤d := by omega
  apply through1433to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

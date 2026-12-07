import PairUse
import CompInterval186x1481to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1481 {d : ℕ} (h : Possible 1481 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1481*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1489≤d := by omega
  apply through1481to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

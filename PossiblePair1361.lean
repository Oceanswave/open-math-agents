import PairUse
import CompInterval171x1361to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1361 {d : ℕ} (h : Possible 1361 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1361*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1369≤d := by omega
  apply through1361to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

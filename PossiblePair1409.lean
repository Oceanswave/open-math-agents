import PairUse
import CompInterval177x1409to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1409 {d : ℕ} (h : Possible 1409 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1409*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1417≤d := by omega
  apply through1409to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

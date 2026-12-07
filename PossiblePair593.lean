import PairUse
import CompInterval321x593to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible593 {d : ℕ} (h : Possible 593 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (593*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2569≤d := by omega
  apply through593to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

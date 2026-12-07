import PairUse
import CompInterval200x953to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible953 {d : ℕ} (h : Possible 953 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (953*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1601≤d := by omega
  apply through953to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

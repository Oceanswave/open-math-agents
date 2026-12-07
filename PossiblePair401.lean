import PairUse
import CompInterval474x401to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible401 {d : ℕ} (h : Possible 401 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (401*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 3793≤d := by omega
  apply through401to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

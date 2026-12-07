import PairUse
import CompInterval424x449to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible449 {d : ℕ} (h : Possible 449 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (449*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 3393≤d := by omega
  apply through449to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

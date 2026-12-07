import PairUse
import CompInterval740x257to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible257 {d : ℕ} (h : Possible 257 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (257*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5921≤d := by omega
  apply through257to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

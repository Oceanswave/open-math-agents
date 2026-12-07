import PairUse
import CompInterval439x433to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible433 {d : ℕ} (h : Possible 433 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (433*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 3513≤d := by omega
  apply through433to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

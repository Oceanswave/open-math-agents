import PairUse
import CompInterval652x5209to25491
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5209 {d : ℕ} (h : Possible 5209 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5209*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5217≤d := by omega
  apply through5209to25491 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

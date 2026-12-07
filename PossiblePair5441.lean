import PairUse
import CompInterval681x5441to24405
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5441 {d : ℕ} (h : Possible 5441 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5441*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5449≤d := by omega
  apply through5441to24405 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

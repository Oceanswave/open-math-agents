import PairUse
import CompInterval855x6833to19433
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6833 {d : ℕ} (h : Possible 6833 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6833*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6841≤d := by omega
  apply through6833to19433 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

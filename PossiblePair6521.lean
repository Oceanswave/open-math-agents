import PairUse
import CompInterval816x6521to20363
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6521 {d : ℕ} (h : Possible 6521 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6521*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6529≤d := by omega
  apply through6521to20363 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

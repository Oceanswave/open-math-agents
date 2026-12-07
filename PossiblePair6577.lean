import PairUse
import CompInterval823x6577to20189
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6577 {d : ℕ} (h : Possible 6577 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6577*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6585≤d := by omega
  apply through6577to20189 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

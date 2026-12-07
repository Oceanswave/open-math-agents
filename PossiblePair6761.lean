import PairUse
import CompInterval846x6761to19640
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6761 {d : ℕ} (h : Possible 6761 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6761*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6769≤d := by omega
  apply through6761to19640 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

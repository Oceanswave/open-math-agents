import PairUse
import CompInterval820x6553to20263
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6553 {d : ℕ} (h : Possible 6553 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6553*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6561≤d := by omega
  apply through6553to20263 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

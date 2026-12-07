import PairUse
import CompInterval531x4241to31310
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4241 {d : ℕ} (h : Possible 4241 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4241*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4249≤d := by omega
  apply through4241to31310 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

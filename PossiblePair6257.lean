import PairUse
import CompInterval783x6257to21222
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6257 {d : ℕ} (h : Possible 6257 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6257*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6265≤d := by omega
  apply through6257to21222 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

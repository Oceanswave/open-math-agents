import PairUse
import CompInterval792x6329to20980
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6329 {d : ℕ} (h : Possible 6329 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6329*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6337≤d := by omega
  apply through6329to20980 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

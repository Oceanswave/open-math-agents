import PairUse
import CompInterval535x4273to31075
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4273 {d : ℕ} (h : Possible 4273 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4273*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4281≤d := by omega
  apply through4273to31075 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

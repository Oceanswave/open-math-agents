import PairUse
import CompInterval1131x9041to14687
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9041 {d : ℕ} (h : Possible 9041 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9041*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9049≤d := by omega
  apply through9041to14687 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

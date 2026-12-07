import PairUse
import CompInterval1132x9049to14674
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9049 {d : ℕ} (h : Possible 9049 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9049*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9057≤d := by omega
  apply through9049to14674 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

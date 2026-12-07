import PairUse
import CompInterval1156x9241to14369
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9241 {d : ℕ} (h : Possible 9241 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9241*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9249≤d := by omega
  apply through9241to14369 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval1146x9161to14494
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9161 {d : ℕ} (h : Possible 9161 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9161*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9169≤d := by omega
  apply through9161to14494 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

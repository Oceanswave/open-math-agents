import PairUse
import CompInterval1047x8369to15866
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8369 {d : ℕ} (h : Possible 8369 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8369*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8377≤d := by omega
  apply through8369to15866 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

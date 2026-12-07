import PairUse
import CompInterval936x7481to17749
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7481 {d : ℕ} (h : Possible 7481 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7481*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7489≤d := by omega
  apply through7481to17749 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

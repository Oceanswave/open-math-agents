import PairUse
import CompInterval960x7673to17305
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7673 {d : ℕ} (h : Possible 7673 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7673*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7681≤d := by omega
  apply through7673to17305 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

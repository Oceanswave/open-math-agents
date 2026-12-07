import PairUse
import CompInterval937x7489to17731
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7489 {d : ℕ} (h : Possible 7489 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7489*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7497≤d := by omega
  apply through7489to17731 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

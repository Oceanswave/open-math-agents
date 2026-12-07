import PairUse
import CompInterval1185x9473to14017
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9473 {d : ℕ} (h : Possible 9473 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9473*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9481≤d := by omega
  apply through9473to14017 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

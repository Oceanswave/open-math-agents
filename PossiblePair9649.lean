import PairUse
import CompInterval1207x9649to13761
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9649 {d : ℕ} (h : Possible 9649 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9649*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9657≤d := by omega
  apply through9649to13761 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

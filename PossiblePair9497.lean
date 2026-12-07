import PairUse
import CompInterval1188x9497to13982
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9497 {d : ℕ} (h : Possible 9497 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9497*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9505≤d := by omega
  apply through9497to13982 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval1230x9833to13504
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9833 {d : ℕ} (h : Possible 9833 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9833*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9841≤d := by omega
  apply through9833to13504 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

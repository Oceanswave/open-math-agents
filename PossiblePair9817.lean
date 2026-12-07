import PairUse
import CompInterval1228x9817to13526
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9817 {d : ℕ} (h : Possible 9817 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9817*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9825≤d := by omega
  apply through9817to13526 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

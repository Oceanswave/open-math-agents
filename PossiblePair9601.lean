import PairUse
import CompInterval1201x9601to13830
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9601 {d : ℕ} (h : Possible 9601 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9601*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9609≤d := by omega
  apply through9601to13830 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

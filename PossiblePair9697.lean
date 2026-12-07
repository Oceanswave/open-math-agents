import PairUse
import CompInterval1213x9697to13693
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9697 {d : ℕ} (h : Possible 9697 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9697*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9705≤d := by omega
  apply through9697to13693 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

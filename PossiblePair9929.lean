import PairUse
import CompInterval1242x9929to13373
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9929 {d : ℕ} (h : Possible 9929 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9929*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9937≤d := by omega
  apply through9929to13373 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval1216x9721to13659
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9721 {d : ℕ} (h : Possible 9721 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9721*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9729≤d := by omega
  apply through9721to13659 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

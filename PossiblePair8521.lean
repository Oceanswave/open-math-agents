import PairUse
import CompInterval1066x8521to15583
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8521 {d : ℕ} (h : Possible 8521 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8521*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8529≤d := by omega
  apply through8521to15583 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

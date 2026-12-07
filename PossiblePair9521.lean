import PairUse
import CompInterval1191x9521to13946
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9521 {d : ℕ} (h : Possible 9521 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9521*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9529≤d := by omega
  apply through9521to13946 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

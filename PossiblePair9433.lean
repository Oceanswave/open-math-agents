import PairUse
import CompInterval1180x9433to14076
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9433 {d : ℕ} (h : Possible 9433 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9433*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9441≤d := by omega
  apply through9433to14076 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

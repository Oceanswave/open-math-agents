import PairUse
import CompInterval1161x9281to14307
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9281 {d : ℕ} (h : Possible 9281 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9281*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9289≤d := by omega
  apply through9281to14307 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

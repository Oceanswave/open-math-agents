import PairUse
import CompInterval1173x9377to14161
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9377 {d : ℕ} (h : Possible 9377 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9377*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9385≤d := by omega
  apply through9377to14161 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

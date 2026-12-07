import PairUse
import CompInterval1126x9001to14752
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9001 {d : ℕ} (h : Possible 9001 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9001*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9009≤d := by omega
  apply through9001to14752 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

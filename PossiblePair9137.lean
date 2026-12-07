import PairUse
import CompInterval1143x9137to14532
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9137 {d : ℕ} (h : Possible 9137 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9137*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9145≤d := by omega
  apply through9137to14532 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval627x5009to26509
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5009 {d : ℕ} (h : Possible 5009 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5009*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5017≤d := by omega
  apply through5009to26509 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

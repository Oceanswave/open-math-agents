import PairUse
import CompInterval1388x137to119400
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible137 {d : ℕ} (h : Possible 137 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (137*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 11105≤d := by omega
  apply through137to119400 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

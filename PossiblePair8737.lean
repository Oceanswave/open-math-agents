import PairUse
import CompInterval1093x8737to15198
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8737 {d : ℕ} (h : Possible 8737 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8737*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8745≤d := by omega
  apply through8737to15198 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

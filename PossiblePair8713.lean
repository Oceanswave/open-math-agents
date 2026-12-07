import PairUse
import CompInterval1090x8713to15240
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8713 {d : ℕ} (h : Possible 8713 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8713*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8721≤d := by omega
  apply through8713to15240 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

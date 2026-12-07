import PairUse
import CompInterval1087x8689to15282
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8689 {d : ℕ} (h : Possible 8689 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8689*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8697≤d := by omega
  apply through8689to15282 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

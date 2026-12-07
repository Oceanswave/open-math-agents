import PairUse
import CompInterval1252x10009to13266
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible10009 {d : ℕ} (h : Possible 10009 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (10009*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 10017≤d := by omega
  apply through10009to13266 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

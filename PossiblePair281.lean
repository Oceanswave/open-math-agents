import PairUse
import CompInterval677x281to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible281 {d : ℕ} (h : Possible 281 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (281*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5417≤d := by omega
  apply through281to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval975x7793to17039
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7793 {d : ℕ} (h : Possible 7793 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7793*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7801≤d := by omega
  apply through7793to17039 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval187x1489to89179
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1489 {d : ℕ} (h : Possible 1489 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1489*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1497≤d := by omega
  apply through1489to89179 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval645x5153to25769
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5153 {d : ℕ} (h : Possible 5153 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5153*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5161≤d := by omega
  apply through5153to25769 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

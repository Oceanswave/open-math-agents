import PairUse
import CompInterval985x193to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible193 {d : ℕ} (h : Possible 193 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (193*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7881≤d := by omega
  apply through193to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

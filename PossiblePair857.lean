import PairUse
import CompInterval222x857to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible857 {d : ℕ} (h : Possible 857 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (857*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1777≤d := by omega
  apply through857to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

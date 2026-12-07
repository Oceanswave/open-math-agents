import PairUse
import CompInterval308x617to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible617 {d : ℕ} (h : Possible 617 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (617*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2465≤d := by omega
  apply through617to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

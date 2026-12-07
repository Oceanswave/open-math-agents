import PairUse
import CompInterval248x769to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible769 {d : ℕ} (h : Possible 769 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (769*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1985≤d := by omega
  apply through769to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

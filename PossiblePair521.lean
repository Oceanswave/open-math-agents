import PairUse
import CompInterval365x521to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible521 {d : ℕ} (h : Possible 521 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (521*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2921≤d := by omega
  apply through521to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

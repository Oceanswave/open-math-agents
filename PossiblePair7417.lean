import PairUse
import CompInterval928x7417to17903
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7417 {d : ℕ} (h : Possible 7417 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7417*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7425≤d := by omega
  apply through7417to17903 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

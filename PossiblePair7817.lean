import PairUse
import CompInterval978x7817to16987
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7817 {d : ℕ} (h : Possible 7817 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7817*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7825≤d := by omega
  apply through7817to16987 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

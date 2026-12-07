import PairUse
import CompInterval697x5569to23844
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5569 {d : ℕ} (h : Possible 5569 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5569*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5577≤d := by omega
  apply through5569to23844 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

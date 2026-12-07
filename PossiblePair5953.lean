import PairUse
import CompInterval745x5953to22306
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5953 {d : ℕ} (h : Possible 5953 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5953*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5961≤d := by omega
  apply through5953to22306 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval925x7393to17961
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7393 {d : ℕ} (h : Possible 7393 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7393*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7401≤d := by omega
  apply through7393to17961 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

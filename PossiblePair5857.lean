import PairUse
import CompInterval733x5857to22671
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5857 {d : ℕ} (h : Possible 5857 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5857*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5865≤d := by omega
  apply through5857to22671 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

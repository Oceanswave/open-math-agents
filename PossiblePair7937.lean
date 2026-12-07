import PairUse
import CompInterval993x7937to16730
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7937 {d : ℕ} (h : Possible 7937 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7937*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7945≤d := by omega
  apply through7937to16730 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

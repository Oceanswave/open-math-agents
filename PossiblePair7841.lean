import PairUse
import CompInterval981x7841to16935
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7841 {d : ℕ} (h : Possible 7841 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7841*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7849≤d := by omega
  apply through7841to16935 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

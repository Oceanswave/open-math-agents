import PairUse
import CompInterval930x7433to17864
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7433 {d : ℕ} (h : Possible 7433 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7433*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7441≤d := by omega
  apply through7433to17864 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

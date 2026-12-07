import PairUse
import CompInterval876x7001to18966
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7001 {d : ℕ} (h : Possible 7001 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7001*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7009≤d := by omega
  apply through7001to18966 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

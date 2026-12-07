import PairUse
import CompInterval957x7649to17360
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7649 {d : ℕ} (h : Possible 7649 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7649*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7657≤d := by omega
  apply through7649to17360 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

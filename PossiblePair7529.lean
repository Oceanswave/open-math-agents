import PairUse
import CompInterval942x7529to17636
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7529 {d : ℕ} (h : Possible 7529 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7529*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7537≤d := by omega
  apply through7529to17636 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

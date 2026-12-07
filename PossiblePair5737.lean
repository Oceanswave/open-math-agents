import PairUse
import CompInterval718x5737to23145
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5737 {d : ℕ} (h : Possible 5737 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5737*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5745≤d := by omega
  apply through5737to23145 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval640x5113to25970
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5113 {d : ℕ} (h : Possible 5113 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5113*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5121≤d := by omega
  apply through5113to25970 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval552x4409to30117
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4409 {d : ℕ} (h : Possible 4409 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4409*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4417≤d := by omega
  apply through4409to30117 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

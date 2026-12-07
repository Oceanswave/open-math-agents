import PairUse
import CompInterval583x4657to28513
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4657 {d : ℕ} (h : Possible 4657 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4657*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4665≤d := by omega
  apply through4657to28513 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

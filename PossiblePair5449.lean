import PairUse
import CompInterval682x5449to24369
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5449 {d : ℕ} (h : Possible 5449 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5449*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5457≤d := by omega
  apply through5449to24369 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

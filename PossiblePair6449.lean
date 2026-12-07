import PairUse
import CompInterval807x6449to20590
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6449 {d : ℕ} (h : Possible 6449 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6449*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6457≤d := by omega
  apply through6449to20590 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval675x5393to24622
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5393 {d : ℕ} (h : Possible 5393 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5393*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5401≤d := by omega
  apply through5393to24622 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

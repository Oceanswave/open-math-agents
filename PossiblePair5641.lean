import PairUse
import CompInterval706x5641to23539
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5641 {d : ℕ} (h : Possible 5641 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5641*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5649≤d := by omega
  apply through5641to23539 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

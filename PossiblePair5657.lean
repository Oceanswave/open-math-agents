import PairUse
import CompInterval708x5657to23473
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5657 {d : ℕ} (h : Possible 5657 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5657*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5665≤d := by omega
  apply through5657to23473 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval736x5881to22579
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5881 {d : ℕ} (h : Possible 5881 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5881*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5889≤d := by omega
  apply through5881to22579 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

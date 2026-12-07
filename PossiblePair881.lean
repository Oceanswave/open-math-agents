import PairUse
import CompInterval216x881to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible881 {d : ℕ} (h : Possible 881 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (881*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1729≤d := by omega
  apply through881to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

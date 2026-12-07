import PairUse
import CompInterval661x5281to25144
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5281 {d : ℕ} (h : Possible 5281 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5281*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5289≤d := by omega
  apply through5281to25144 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

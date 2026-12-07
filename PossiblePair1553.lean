import PairUse
import CompInterval195x1553to85504
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1553 {d : ℕ} (h : Possible 1553 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1553*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1561≤d := by omega
  apply through1553to85504 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

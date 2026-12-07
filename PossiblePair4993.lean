import PairUse
import CompInterval625x4993to26594
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4993 {d : ℕ} (h : Possible 4993 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4993*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5001≤d := by omega
  apply through4993to26594 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

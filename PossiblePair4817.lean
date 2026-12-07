import PairUse
import CompInterval603x4817to27566
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4817 {d : ℕ} (h : Possible 4817 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4817*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4825≤d := by omega
  apply through4817to27566 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

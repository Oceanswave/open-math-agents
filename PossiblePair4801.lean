import PairUse
import CompInterval601x4801to27658
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4801 {d : ℕ} (h : Possible 4801 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4801*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4809≤d := by omega
  apply through4801to27658 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

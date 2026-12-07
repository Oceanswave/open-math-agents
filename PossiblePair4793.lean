import PairUse
import CompInterval600x4793to27704
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4793 {d : ℕ} (h : Possible 4793 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4793*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4801≤d := by omega
  apply through4793to27704 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

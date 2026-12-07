import PairUse
import CompInterval1077x8609to15424
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8609 {d : ℕ} (h : Possible 8609 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8609*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8617≤d := by omega
  apply through8609to15424 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

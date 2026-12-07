import PairUse
import CompInterval202x1609to82528
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1609 {d : ℕ} (h : Possible 1609 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1609*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1617≤d := by omega
  apply through1609to82528 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

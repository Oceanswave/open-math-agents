import PairUse
import CompInterval283x673to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible673 {d : ℕ} (h : Possible 673 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (673*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2265≤d := by omega
  apply through673to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

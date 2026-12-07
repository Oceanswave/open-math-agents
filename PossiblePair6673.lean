import PairUse
import CompInterval835x6673to19899
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6673 {d : ℕ} (h : Possible 6673 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6673*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6681≤d := by omega
  apply through6673to19899 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

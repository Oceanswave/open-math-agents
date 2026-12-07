import PairUse
import CompInterval1096x8761to15156
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8761 {d : ℕ} (h : Possible 8761 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8761*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8769≤d := by omega
  apply through8761to15156 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval163x1297to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1297 {d : ℕ} (h : Possible 1297 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1297*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1305≤d := by omega
  apply through1297to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

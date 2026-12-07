import PairUse
import CompInterval166x1321to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1321 {d : ℕ} (h : Possible 1321 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1321*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1329≤d := by omega
  apply through1321to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

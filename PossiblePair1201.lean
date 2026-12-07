import PairUse
import CompInterval159x1201to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1201 {d : ℕ} (h : Possible 1201 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1201*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1273≤d := by omega
  apply through1201to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

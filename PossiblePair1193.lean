import PairUse
import CompInterval160x1193to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1193 {d : ℕ} (h : Possible 1193 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1193*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1281≤d := by omega
  apply through1193to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

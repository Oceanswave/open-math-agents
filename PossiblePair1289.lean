import PairUse
import CompInterval162x1289to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1289 {d : ℕ} (h : Possible 1289 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1289*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1297≤d := by omega
  apply through1289to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

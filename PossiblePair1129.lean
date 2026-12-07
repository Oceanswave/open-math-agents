import PairUse
import CompInterval169x1129to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1129 {d : ℕ} (h : Possible 1129 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1129*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1353≤d := by omega
  apply through1129to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

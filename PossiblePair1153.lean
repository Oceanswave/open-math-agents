import PairUse
import CompInterval165x1153to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1153 {d : ℕ} (h : Possible 1153 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1153*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1321≤d := by omega
  apply through1153to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

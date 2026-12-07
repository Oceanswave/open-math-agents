import PairUse
import CompInterval789x241to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible241 {d : ℕ} (h : Possible 241 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (241*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6313≤d := by omega
  apply through241to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

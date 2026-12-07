import PairUse
import CompInterval174x1097to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1097 {d : ℕ} (h : Possible 1097 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1097*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1393≤d := by omega
  apply through1097to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

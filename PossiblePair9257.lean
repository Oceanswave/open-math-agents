import PairUse
import CompInterval1158x9257to14344
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9257 {d : ℕ} (h : Possible 9257 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9257*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9265≤d := by omega
  apply through9257to14344 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

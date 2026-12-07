import PairUse
import CompInterval1048x8377to15851
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8377 {d : ℕ} (h : Possible 8377 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8377*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8385≤d := by omega
  apply through8377to15851 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

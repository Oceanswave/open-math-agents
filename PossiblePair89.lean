import PairUse
import CompInterval2136x89to281821
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible89 {d : ℕ} (h : Possible 89 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (89*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 17089≤d := by omega
  apply through89to281821 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

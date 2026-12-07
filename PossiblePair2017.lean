import PairUse
import CompInterval253x2017to65834
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible2017 {d : ℕ} (h : Possible 2017 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (2017*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2025≤d := by omega
  apply through2017to65834 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

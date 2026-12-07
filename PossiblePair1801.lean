import PairUse
import CompInterval226x1801to73730
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1801 {d : ℕ} (h : Possible 1801 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1801*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1809≤d := by omega
  apply through1801to73730 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

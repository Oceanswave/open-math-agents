import PairUse
import CompInterval235x809to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible809 {d : ℕ} (h : Possible 809 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (809*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1881≤d := by omega
  apply through809to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

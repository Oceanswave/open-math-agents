import PairUse
import CompInterval317x601to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible601 {d : ℕ} (h : Possible 601 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (601*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2537≤d := by omega
  apply through601to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

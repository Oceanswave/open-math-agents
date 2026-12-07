import PairUse
import CompInterval334x569to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible569 {d : ℕ} (h : Possible 569 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (569*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2673≤d := by omega
  apply through569to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

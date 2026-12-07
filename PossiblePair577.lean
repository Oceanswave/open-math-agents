import PairUse
import CompInterval330x577to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible577 {d : ℕ} (h : Possible 577 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (577*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2641≤d := by omega
  apply through577to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

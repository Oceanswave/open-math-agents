import PairUse
import CompInterval205x929to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible929 {d : ℕ} (h : Possible 929 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (929*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1641≤d := by omega
  apply through929to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

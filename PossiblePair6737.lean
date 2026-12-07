import PairUse
import CompInterval843x6737to19710
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6737 {d : ℕ} (h : Possible 6737 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6737*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6745≤d := by omega
  apply through6737to19710 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

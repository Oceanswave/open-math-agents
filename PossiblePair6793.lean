import PairUse
import CompInterval850x6793to19547
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6793 {d : ℕ} (h : Possible 6793 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6793*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6801≤d := by omega
  apply through6793to19547 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval765x6113to21722
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6113 {d : ℕ} (h : Possible 6113 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6113*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6121≤d := by omega
  apply through6113to21722 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

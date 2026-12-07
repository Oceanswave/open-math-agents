import PairUse
import CompInterval858x6857to19365
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6857 {d : ℕ} (h : Possible 6857 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6857*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6865≤d := by omega
  apply through6857to19365 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

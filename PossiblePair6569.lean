import PairUse
import CompInterval822x6569to20214
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6569 {d : ℕ} (h : Possible 6569 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6569*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6577≤d := by omega
  apply through6569to20214 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

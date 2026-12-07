import PairUse
import CompInterval796x6361to20875
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6361 {d : ℕ} (h : Possible 6361 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6361*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6369≤d := by omega
  apply through6361to20875 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

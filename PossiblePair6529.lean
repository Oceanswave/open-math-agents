import PairUse
import CompInterval817x6529to20338
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6529 {d : ℕ} (h : Possible 6529 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6529*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6537≤d := by omega
  apply through6529to20338 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

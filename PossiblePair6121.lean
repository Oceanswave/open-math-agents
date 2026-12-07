import PairUse
import CompInterval766x6121to21693
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6121 {d : ℕ} (h : Possible 6121 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6121*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6129≤d := by omega
  apply through6121to21693 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

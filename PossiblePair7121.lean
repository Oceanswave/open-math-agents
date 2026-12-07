import PairUse
import CompInterval891x7121to18647
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7121 {d : ℕ} (h : Possible 7121 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7121*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7129≤d := by omega
  apply through7121to18647 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval985x7873to16866
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7873 {d : ℕ} (h : Possible 7873 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7873*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7881≤d := by omega
  apply through7873to16866 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

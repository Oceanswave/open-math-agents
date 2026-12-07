import PairUse
import CompInterval922x7369to18019
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7369 {d : ℕ} (h : Possible 7369 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7369*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7377≤d := by omega
  apply through7369to18019 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

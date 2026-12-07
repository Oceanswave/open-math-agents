import PairUse
import CompInterval913x7297to18197
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7297 {d : ℕ} (h : Possible 7297 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7297*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7305≤d := by omega
  apply through7297to18197 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

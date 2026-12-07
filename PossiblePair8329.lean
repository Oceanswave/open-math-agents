import PairUse
import CompInterval1042x8329to15942
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8329 {d : ℕ} (h : Possible 8329 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8329*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8337≤d := by omega
  apply through8329to15942 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

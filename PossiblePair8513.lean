import PairUse
import CompInterval1065x8513to15598
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8513 {d : ℕ} (h : Possible 8513 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8513*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8521≤d := by omega
  apply through8513to15598 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

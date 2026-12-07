import PairUse
import CompInterval1068x8537to15554
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8537 {d : ℕ} (h : Possible 8537 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8537*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8545≤d := by omega
  apply through8537to15554 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

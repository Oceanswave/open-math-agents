import PairUse
import CompInterval1002x8009to16579
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8009 {d : ℕ} (h : Possible 8009 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8009*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8017≤d := by omega
  apply through8009to16579 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

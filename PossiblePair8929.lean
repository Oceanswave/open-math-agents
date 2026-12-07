import PairUse
import CompInterval1117x8929to14871
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8929 {d : ℕ} (h : Possible 8929 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8929*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8937≤d := by omega
  apply through8929to14871 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

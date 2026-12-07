import PairUse
import CompInterval1122x8969to14805
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8969 {d : ℕ} (h : Possible 8969 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8969*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8977≤d := by omega
  apply through8969to14805 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

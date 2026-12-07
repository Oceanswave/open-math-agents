import PairUse
import CompInterval1086x8681to15296
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8681 {d : ℕ} (h : Possible 8681 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8681*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8689≤d := by omega
  apply through8681to15296 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval558x4457to29793
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4457 {d : ℕ} (h : Possible 4457 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4457*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4465≤d := by omega
  apply through4457to29793 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

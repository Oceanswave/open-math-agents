import PairUse
import CompInterval1107x8849to15005
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8849 {d : ℕ} (h : Possible 8849 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8849*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8857≤d := by omega
  apply through8849to15005 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

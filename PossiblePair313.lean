import PairUse
import CompInterval608x313to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible313 {d : ℕ} (h : Possible 313 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (313*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4865≤d := by omega
  apply through313to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

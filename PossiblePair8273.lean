import PairUse
import CompInterval1035x8273to16050
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8273 {d : ℕ} (h : Possible 8273 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8273*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8281≤d := by omega
  apply through8273to16050 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

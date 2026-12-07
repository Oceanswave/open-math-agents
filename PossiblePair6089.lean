import PairUse
import CompInterval762x6089to21807
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6089 {d : ℕ} (h : Possible 6089 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6089*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6097≤d := by omega
  apply through6089to21807 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

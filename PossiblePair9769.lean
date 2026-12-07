import PairUse
import CompInterval1222x9769to13592
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9769 {d : ℕ} (h : Possible 9769 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9769*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9777≤d := by omega
  apply through9769to13592 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

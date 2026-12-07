import PairUse
import CompInterval1152x9209to14419
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9209 {d : ℕ} (h : Possible 9209 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9209*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9217≤d := by omega
  apply through9209to14419 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

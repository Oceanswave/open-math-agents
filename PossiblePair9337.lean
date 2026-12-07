import PairUse
import CompInterval1168x9337to14221
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9337 {d : ℕ} (h : Possible 9337 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9337*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9345≤d := by omega
  apply through9337to14221 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

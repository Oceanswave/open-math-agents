import PairUse
import CompInterval543x4337to30617
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4337 {d : ℕ} (h : Possible 4337 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4337*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4345≤d := by omega
  apply through4337to30617 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

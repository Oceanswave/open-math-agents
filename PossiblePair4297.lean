import PairUse
import CompInterval538x4297to30902
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4297 {d : ℕ} (h : Possible 4297 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4297*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4305≤d := by omega
  apply through4297to30902 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

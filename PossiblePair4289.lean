import PairUse
import CompInterval537x4289to30960
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4289 {d : ℕ} (h : Possible 4289 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4289*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4297≤d := by omega
  apply through4289to30960 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

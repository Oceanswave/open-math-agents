import PairUse
import CompInterval585x4673to28415
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4673 {d : ℕ} (h : Possible 4673 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4673*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4681≤d := by omega
  apply through4673to28415 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval526x4201to31608
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4201 {d : ℕ} (h : Possible 4201 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4201*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4209≤d := by omega
  apply through4201to31608 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

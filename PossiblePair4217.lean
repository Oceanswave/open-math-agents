import PairUse
import CompInterval528x4217to31488
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4217 {d : ℕ} (h : Possible 4217 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4217*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4225≤d := by omega
  apply through4217to31488 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

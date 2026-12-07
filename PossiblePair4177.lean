import PairUse
import CompInterval523x4177to31790
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4177 {d : ℕ} (h : Possible 4177 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4177*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4185≤d := by omega
  apply through4177to31790 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

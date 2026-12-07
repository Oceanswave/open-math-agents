import PairUse
import CompInterval520x4153to31973
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4153 {d : ℕ} (h : Possible 4153 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4153*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4161≤d := by omega
  apply through4153to31973 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

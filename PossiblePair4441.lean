import PairUse
import CompInterval556x4441to29900
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4441 {d : ℕ} (h : Possible 4441 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4441*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4449≤d := by omega
  apply through4441to29900 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval618x4937to26896
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4937 {d : ℕ} (h : Possible 4937 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4937*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4945≤d := by omega
  apply through4937to26896 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

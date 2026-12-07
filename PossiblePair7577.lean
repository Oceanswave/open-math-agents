import PairUse
import CompInterval948x7577to17525
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7577 {d : ℕ} (h : Possible 7577 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7577*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7585≤d := by omega
  apply through7577to17525 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

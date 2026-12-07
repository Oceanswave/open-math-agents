import PairUse
import CompInterval223x1777to74725
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1777 {d : ℕ} (h : Possible 1777 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1777*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1785≤d := by omega
  apply through1777to74725 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

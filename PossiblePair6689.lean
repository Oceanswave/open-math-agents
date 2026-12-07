import PairUse
import CompInterval837x6689to19851
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6689 {d : ℕ} (h : Possible 6689 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6689*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6697≤d := by omega
  apply through6689to19851 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

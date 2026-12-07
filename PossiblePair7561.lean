import PairUse
import CompInterval946x7561to17562
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7561 {d : ℕ} (h : Possible 7561 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7561*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7569≤d := by omega
  apply through7561to17562 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

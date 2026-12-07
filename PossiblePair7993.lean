import PairUse
import CompInterval1000x7993to16613
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7993 {d : ℕ} (h : Possible 7993 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7993*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8001≤d := by omega
  apply through7993to16613 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval933x7457to17807
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7457 {d : ℕ} (h : Possible 7457 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7457*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7465≤d := by omega
  apply through7457to17807 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

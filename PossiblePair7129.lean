import PairUse
import CompInterval892x7129to18626
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7129 {d : ℕ} (h : Possible 7129 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7129*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7137≤d := by omega
  apply through7129to18626 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

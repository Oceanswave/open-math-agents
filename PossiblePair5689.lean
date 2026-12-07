import PairUse
import CompInterval712x5689to23341
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5689 {d : ℕ} (h : Possible 5689 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5689*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5697≤d := by omega
  apply through5689to23341 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

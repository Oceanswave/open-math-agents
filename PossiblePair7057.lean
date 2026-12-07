import PairUse
import CompInterval883x7057to18816
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7057 {d : ℕ} (h : Possible 7057 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7057*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7065≤d := by omega
  apply through7057to18816 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

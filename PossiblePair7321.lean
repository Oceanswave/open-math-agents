import PairUse
import CompInterval916x7321to18137
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7321 {d : ℕ} (h : Possible 7321 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7321*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7329≤d := by omega
  apply through7321to18137 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

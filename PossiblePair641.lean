import PairUse
import CompInterval297x641to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible641 {d : ℕ} (h : Possible 641 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (641*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2377≤d := by omega
  apply through641to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

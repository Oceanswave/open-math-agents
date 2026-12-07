import PairUse
import CompInterval201x1601to82940
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1601 {d : ℕ} (h : Possible 1601 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1601*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1609≤d := by omega
  apply through1601to82940 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

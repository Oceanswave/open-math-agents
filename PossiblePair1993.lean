import PairUse
import CompInterval250x1993to66627
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1993 {d : ℕ} (h : Possible 1993 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1993*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 2001≤d := by omega
  apply through1993to66627 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

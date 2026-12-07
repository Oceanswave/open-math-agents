import PairUse
import CompInterval622x4969to26723
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4969 {d : ℕ} (h : Possible 4969 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4969*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4977≤d := by omega
  apply through4969to26723 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval561x4481to29633
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4481 {d : ℕ} (h : Possible 4481 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4481*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4489≤d := by omega
  apply through4481to29633 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

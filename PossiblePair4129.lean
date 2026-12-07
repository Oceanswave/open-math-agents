import PairUse
import CompInterval517x4129to32159
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4129 {d : ℕ} (h : Possible 4129 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4129*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4137≤d := by omega
  apply through4129to32159 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

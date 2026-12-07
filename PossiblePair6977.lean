import PairUse
import CompInterval873x6977to19032
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6977 {d : ℕ} (h : Possible 6977 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6977*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6985≤d := by omega
  apply through6977to19032 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

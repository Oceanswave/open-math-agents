import PairUse
import CompInterval213x1697to78248
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1697 {d : ℕ} (h : Possible 1697 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1697*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1705≤d := by omega
  apply through1697to78248 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

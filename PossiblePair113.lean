import PairUse
import CompInterval1682x113to175236
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible113 {d : ℕ} (h : Possible 113 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (113*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 13457≤d := by omega
  apply through113to175236 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

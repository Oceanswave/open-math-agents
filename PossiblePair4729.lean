import PairUse
import CompInterval592x4729to28079
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4729 {d : ℕ} (h : Possible 4729 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4729*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4737≤d := by omega
  apply through4729to28079 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

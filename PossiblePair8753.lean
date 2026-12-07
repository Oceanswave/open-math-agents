import PairUse
import CompInterval1095x8753to15170
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8753 {d : ℕ} (h : Possible 8753 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8753*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8761≤d := by omega
  apply through8753to15170 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval970x7753to17127
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7753 {d : ℕ} (h : Possible 7753 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7753*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7761≤d := by omega
  apply through7753to17127 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

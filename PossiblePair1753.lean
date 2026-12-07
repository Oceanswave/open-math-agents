import PairUse
import CompInterval220x1753to75748
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1753 {d : ℕ} (h : Possible 1753 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1753*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1761≤d := by omega
  apply through1753to75748 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

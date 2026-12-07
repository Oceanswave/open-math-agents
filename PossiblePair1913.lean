import PairUse
import CompInterval240x1913to69413
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1913 {d : ℕ} (h : Possible 1913 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1913*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1921≤d := by omega
  apply through1913to69413 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

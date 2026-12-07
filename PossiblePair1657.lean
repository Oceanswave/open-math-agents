import PairUse
import CompInterval208x1657to80137
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1657 {d : ℕ} (h : Possible 1657 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1657*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1665≤d := by omega
  apply through1657to80137 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

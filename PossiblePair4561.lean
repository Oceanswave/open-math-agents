import PairUse
import CompInterval571x4561to29113
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4561 {d : ℕ} (h : Possible 4561 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4561*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4569≤d := by omega
  apply through4561to29113 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

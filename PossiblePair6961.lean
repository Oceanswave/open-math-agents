import PairUse
import CompInterval871x6961to19075
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6961 {d : ℕ} (h : Possible 6961 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6961*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6969≤d := by omega
  apply through6961to19075 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

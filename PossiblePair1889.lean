import PairUse
import CompInterval237x1889to70295
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1889 {d : ℕ} (h : Possible 1889 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1889*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1897≤d := by omega
  apply through1889to70295 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

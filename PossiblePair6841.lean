import PairUse
import CompInterval856x6841to19410
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6841 {d : ℕ} (h : Possible 6841 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6841*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6849≤d := by omega
  apply through6841to19410 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

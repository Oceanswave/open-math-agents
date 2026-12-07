import PairUse
import CompInterval2604x73to417880
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible73 {d : ℕ} (h : Possible 73 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (73*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 20833≤d := by omega
  apply through73to417880 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

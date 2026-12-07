import PairUse
import CompInterval795x6353to20901
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6353 {d : ℕ} (h : Possible 6353 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6353*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6361≤d := by omega
  apply through6353to20901 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

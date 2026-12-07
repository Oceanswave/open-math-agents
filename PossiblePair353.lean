import PairUse
import CompInterval539x353to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible353 {d : ℕ} (h : Possible 353 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (353*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4313≤d := by omega
  apply through353to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

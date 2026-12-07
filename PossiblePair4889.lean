import PairUse
import CompInterval612x4889to27160
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4889 {d : ℕ} (h : Possible 4889 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4889*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4897≤d := by omega
  apply through4889to27160 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

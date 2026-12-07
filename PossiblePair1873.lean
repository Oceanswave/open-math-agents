import PairUse
import CompInterval235x1873to70895
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1873 {d : ℕ} (h : Possible 1873 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1873*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1881≤d := by omega
  apply through1873to70895 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

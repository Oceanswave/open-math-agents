import PairUse
import CompInterval416x457to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible457 {d : ℕ} (h : Possible 457 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (457*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 3329≤d := by omega
  apply through457to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

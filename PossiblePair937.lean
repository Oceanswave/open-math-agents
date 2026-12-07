import PairUse
import CompInterval203x937to89436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible937 {d : ℕ} (h : Possible 937 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (937*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1625≤d := by omega
  apply through937to89436 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

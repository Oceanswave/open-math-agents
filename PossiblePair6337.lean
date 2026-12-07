import PairUse
import CompInterval793x6337to20954
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6337 {d : ℕ} (h : Possible 6337 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6337*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6345≤d := by omega
  apply through6337to20954 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

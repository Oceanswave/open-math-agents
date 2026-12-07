import PairUse
import CompInterval591x4721to28127
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4721 {d : ℕ} (h : Possible 4721 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4721*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4729≤d := by omega
  apply through4721to28127 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

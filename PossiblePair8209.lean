import PairUse
import CompInterval1027x8209to16175
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8209 {d : ℕ} (h : Possible 8209 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8209*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8217≤d := by omega
  apply through8209to16175 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval636x5081to26134
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5081 {d : ℕ} (h : Possible 5081 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5081*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5089≤d := by omega
  apply through5081to26134 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

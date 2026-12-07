import PairUse
import CompInterval778x6217to21358
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6217 {d : ℕ} (h : Possible 6217 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6217*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6225≤d := by omega
  apply through6217to21358 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

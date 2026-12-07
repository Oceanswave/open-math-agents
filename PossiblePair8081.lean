import PairUse
import CompInterval1011x8081to16432
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8081 {d : ℕ} (h : Possible 8081 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8081*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8089≤d := by omega
  apply through8081to16432 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

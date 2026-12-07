import PairUse
import CompInterval961x7681to17287
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7681 {d : ℕ} (h : Possible 7681 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7681*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7689≤d := by omega
  apply through7681to17287 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

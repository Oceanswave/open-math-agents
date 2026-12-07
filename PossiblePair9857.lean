import PairUse
import CompInterval1233x9857to13471
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9857 {d : ℕ} (h : Possible 9857 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9857*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9865≤d := by omega
  apply through9857to13471 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

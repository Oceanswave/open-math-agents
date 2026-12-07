import PairUse
import CompInterval565x4513to29423
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible4513 {d : ℕ} (h : Possible 4513 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (4513*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 4521≤d := by omega
  apply through4513to29423 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval943x7537to17618
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7537 {d : ℕ} (h : Possible 7537 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7537*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7545≤d := by omega
  apply through7537to17618 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

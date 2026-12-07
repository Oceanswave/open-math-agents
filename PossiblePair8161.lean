import PairUse
import CompInterval1021x8161to16271
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8161 {d : ℕ} (h : Possible 8161 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8161*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8169≤d := by omega
  apply through8161to16271 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

import PairUse
import CompInterval1081x8641to15367
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8641 {d : ℕ} (h : Possible 8641 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8641*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8649≤d := by omega
  apply through8641to15367 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

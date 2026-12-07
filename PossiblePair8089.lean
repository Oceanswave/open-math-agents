import PairUse
import CompInterval1012x8089to16415
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8089 {d : ℕ} (h : Possible 8089 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8089*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8097≤d := by omega
  apply through8089to16415 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

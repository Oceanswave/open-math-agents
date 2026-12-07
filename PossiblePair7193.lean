import PairUse
import CompInterval900x7193to18460
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7193 {d : ℕ} (h : Possible 7193 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7193*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7201≤d := by omega
  apply through7193to18460 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

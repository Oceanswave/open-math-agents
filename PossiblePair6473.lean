import PairUse
import CompInterval810x6473to20514
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6473 {d : ℕ} (h : Possible 6473 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6473*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6481≤d := by omega
  apply through6473to20514 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

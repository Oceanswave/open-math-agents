import PairUse
import CompInterval1038x8297to16004
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8297 {d : ℕ} (h : Possible 8297 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8297*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8305≤d := by omega
  apply through8297to16004 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

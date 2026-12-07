import PairUse
import CompInterval1030x8233to16128
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8233 {d : ℕ} (h : Possible 8233 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8233*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8241≤d := by omega
  apply through8233to16128 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

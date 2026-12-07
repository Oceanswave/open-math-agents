import PairUse
import CompInterval1003x8017to16563
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible8017 {d : ℕ} (h : Possible 8017 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (8017*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 8025≤d := by omega
  apply through8017to16563 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

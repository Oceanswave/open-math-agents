import PairUse
import CompInterval726x5801to22890
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible5801 {d : ℕ} (h : Possible 5801 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (5801*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 5809≤d := by omega
  apply through5801to22890 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

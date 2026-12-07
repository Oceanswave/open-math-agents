import PairUse
import CompInterval760x6073to21865
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6073 {d : ℕ} (h : Possible 6073 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6073*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6081≤d := by omega
  apply through6073to21865 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

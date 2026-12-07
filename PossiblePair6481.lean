import PairUse
import CompInterval811x6481to20488
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible6481 {d : ℕ} (h : Possible 6481 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (6481*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 6489≤d := by omega
  apply through6481to20488 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

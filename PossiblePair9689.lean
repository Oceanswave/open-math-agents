import PairUse
import CompInterval1212x9689to13704
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible9689 {d : ℕ} (h : Possible 9689 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (9689*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 9697≤d := by omega
  apply through9689to13704 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

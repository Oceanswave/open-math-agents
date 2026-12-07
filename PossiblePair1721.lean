import PairUse
import CompInterval216x1721to77157
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible1721 {d : ℕ} (h : Possible 1721 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (1721*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 1729≤d := by omega
  apply through1721to77157 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

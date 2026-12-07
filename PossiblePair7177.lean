import PairUse
import CompInterval898x7177to18501
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible7177 {d : ℕ} (h : Possible 7177 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (7177*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 7185≤d := by omega
  apply through7177to18501 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

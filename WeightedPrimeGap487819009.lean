import Divisor350001Frontier
import SixteenBandsTo487819009
import AllDirections60000000
import LargeDivisorResidue
namespace PowerfulEuclid
theorem gap_to_487819009 {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    15105≤k ∧ b≤2383182757 ∧ (b≤250000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
      (∀ p∈b.primeFactors,p<350001 ∨ 487819009≤p) ∧
      (∀ a d : ℕ, a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 12288≤d) := by
  obtain ⟨kn,bn,bspan,ct,low,semi⟩:=gap_three_fifty lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  refine ⟨kn,bn,bspan,ct,?_,semi⟩
  intro p mem
  rcases low p mem with small|big
  · exact Or.inl small
  · right
    by_contra! outside
    have pr:=Nat.prime_of_mem_primeFactors mem
    have dv:=Nat.dvd_of_mem_primeFactors mem
    have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
    by_cases earlier : p<60000001
    · exact PrimeFactorBound.largeThrough60000000 pr (allowed p mem) (by omega) (by omega) b k x y (by omega) dv xp xy yp cop eq under
    have md:=large_divisor_sixteen pr dv allowed mod (by omega)
    exact PrimeFactorBound.sixteenTo487819009 pr md (by omega) outside b k x y (by omega) dv xp xy yp cop eq under
#print axioms gap_to_487819009
end PowerfulEuclid

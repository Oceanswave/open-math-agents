import Divisor350001
import PossiblePair73
import PossiblePair17
import PossiblePair41
import AllDirections40000000
import SmallSemiThrough12288
namespace PowerfulEuclid
theorem gap_three_fifty {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    15105≤k ∧ b≤2383182757 ∧ (b≤250000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
      (∀ p∈b.primeFactors,p<350001 ∨ 40432089≤p) ∧
      (∀ a d : ℕ, a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 12288≤d) := by
  obtain ⟨km,bm⟩:=PowerfulCofactorCharts.lower15105 start allowedK cop eq limit
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  have span : b≤250000 ∨ 1520417≤b:=by
    by_contra! h
    exact noMiddleFrom250001 (by omega) h.2 sq allowed mod start allowedK xp xy yp cop eq limit
  refine ⟨km,bm,span,at_most_three (by omega) upper sq allowed xp xy yp cop eq under,?_,?_⟩
  · intro p mem
    by_contra! h
    by_cases mid : p<1520417
    · exact divisor_three_fifty PrimeFactorBound.SmallComplement.possible17 PrimeFactorBound.SmallComplement.possible41 PrimeFactorBound.SmallComplement.possible73
        mem h.1 mid lower upper sq allowed mod start allowedK xp xy yp cop eq limit
    · exact PrimeFactorBound.largeThrough40000000 (Nat.prime_of_mem_primeFactors mem) (allowed p mem)
        (by omega) h.2 b k x y (by omega) (Nat.dvd_of_mem_primeFactors mem) xp xy yp cop eq under
  · intro a d ap dp lt prod large
    have pa : a∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨ap,prod ▸ dvd_mul_right a d,by omega⟩
    have pd : d∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨dp,prod ▸ dvd_mul_left d a,by omega⟩
    by_contra! small
    have clear_:=PrimeFactorBound.SmallSemiprime.through12288 ap (allowed a pa) dp (allowed d pd) lt
      (prod ▸ large) (prod ▸ mod) small
    exact clear_ b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq under
#print axioms gap_three_fifty
end PowerfulEuclid


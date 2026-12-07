import DivisorHalfMillion
import PossiblePair17
import PossiblePair41
import AllDirections40000000
import SmallSemiThrough8192
namespace PowerfulEuclid
theorem gap_forty {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    13953≤k ∧ b≤2512615907 ∧ (b≤250000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
      (∀ p∈b.primeFactors,p<500001 ∨ 40432089≤p) ∧
      (∀ a d : ℕ, a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 8192≤d) := by
  obtain ⟨km,bm⟩:=PowerfulCofactorCharts.lower13953 start allowedK cop eq limit
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  have span : b≤250000 ∨ 1520417≤b:=by
    by_contra! h
    exact noMiddleFrom250001 (by omega) h.2 sq allowed mod start allowedK xp xy yp cop eq limit
  refine ⟨km,bm,span,at_most_three (by omega) upper sq allowed xp xy yp cop eq under,?_,?_⟩
  · intro p mem
    by_contra! h
    by_cases mid : p<1520417
    · exact divisor_half_million PrimeFactorBound.SmallComplement.possible17 PrimeFactorBound.SmallComplement.possible41
        mem h.1 mid lower upper sq allowed mod start allowedK xp xy yp cop eq limit
    · exact PrimeFactorBound.largeThrough40000000 (Nat.prime_of_mem_primeFactors mem) (allowed p mem)
        (by omega) h.2 b k x y (by omega) (Nat.dvd_of_mem_primeFactors mem) xp xy yp cop eq under
  · intro a d ap dp lt prod large
    have pa : a∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨ap,prod ▸ dvd_mul_right a d,by omega⟩
    have pd : d∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨dp,prod ▸ dvd_mul_left d a,by omega⟩
    by_contra! small
    have clear_:=PrimeFactorBound.SmallSemiprime.through8192 ap (allowed a pa) dp (allowed d pd) lt
      (prod ▸ large) (prod ▸ mod) small
    exact clear_ b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq under
#print axioms gap_forty
end PowerfulEuclid


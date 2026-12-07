import WeightedPrimeGap110331649
import CofactorBound22529
import Divisor250001
import PossiblePair89
import SmallSemiThrough12288
namespace PowerfulEuclid
theorem quarter_to_110331649 {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    22529≤k ∧ b≤1825617924 ∧ (b≤250000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
      (∀ p∈b.primeFactors,p<250001 ∨ 110331649≤p) ∧
      (∀ a d : ℕ, a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 12288≤d) := by
  obtain ⟨_,_,span,ct,lim,sieve⟩:=gap_to_110331649 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨km,bmax⟩:=PowerfulCofactorCharts.lower22529 start allowedK cop eq limit
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  refine ⟨km,bmax,span,ct,?_,?_⟩
  · intro p hp
    rcases lim p hp with small|big
    · left
      by_contra! high
      exact divisor_quarter_million PrimeFactorBound.SmallComplement.possible17 PrimeFactorBound.SmallComplement.possible41 PrimeFactorBound.SmallComplement.possible73 PrimeFactorBound.SmallComplement.possible89
        hp high (by omega) lower upper sq allowed mod start allowedK xp xy yp cop eq limit
    · exact Or.inr big
  · intro a d ap dp lt prod large
    have pa : a∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨ap,prod ▸ dvd_mul_right a d,by omega⟩
    have pd : d∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨dp,prod ▸ dvd_mul_left d a,by omega⟩
    by_contra! small
    have clear_:=PrimeFactorBound.SmallSemiprime.through12288 ap (allowed a pa) dp (allowed d pd) lt
      (prod ▸ large) (prod ▸ mod) small
    exact clear_ b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq under
#print axioms quarter_to_110331649
end PowerfulEuclid

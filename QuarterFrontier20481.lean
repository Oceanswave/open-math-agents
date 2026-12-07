import QuarterPrimeGap76777217
import CofactorBound20481
namespace PowerfulEuclid
theorem quarter_cofactor_20481 {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    20481≤k ∧ b≤1945376786 ∧ (b≤250000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
      (∀ p∈b.primeFactors,p<250001 ∨ 76777217≤p) ∧
      (∀ a d : ℕ, a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 12288≤d) := by
  obtain ⟨_,_,span,ct,gap,sem⟩:=quarter_to_76777217 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨kn,bn⟩:=PowerfulCofactorCharts.lower20481 start allowedK cop eq limit
  exact ⟨kn,bn,span,ct,gap,sem⟩
#print axioms quarter_cofactor_20481
end PowerfulEuclid

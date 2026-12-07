import CompositeFrontier110331649
import AllSmallMiddle
import NoMiddleFrom150001
import SmallSemiThrough16384
namespace PowerfulEuclid

theorem composite_shapes {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    (b≤150000 ∨ 1520417≤b) ∧
    (∀ a d:ℕ,a.Prime → d.Prime → a<d → b=a*d → 1520417≤b → 16384≤d ∧ d≤250000) ∧
    (b.primeFactors.card=3 → 25847089≤b ∧ ∃ a c d : ℕ, Five.Good a ∧ Five.Good c ∧ Five.Good d ∧
      a<c ∧ c<d ∧ b=a*c*d ∧ 1520417≤c*d ∧ a≤1201 ∧ 1033≤c ∧ c≤10363 ∧ 1234≤d ∧ d≤89436) := by
  obtain ⟨_,cap,_,_,_,semi,triple⟩:=composite_frontier_110331649 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    exact noMiddleFrom150001 (by omega) bad.2 sq allowed mod start allowedK xp xy yp cop eq limit
  · intro a d ap dp lt prod large
    refine ⟨?_,(semi a d ap dp lt prod large).2⟩
    have pa : a∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨ap,prod ▸ dvd_mul_right a d,by omega⟩
    have pd : d∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨dp,prod ▸ dvd_mul_left d a,by omega⟩
    by_contra! small
    have clear_:=PrimeFactorBound.SmallSemiprime.through16384 ap (allowed a pa) dp (allowed d pd) lt
      (prod ▸ large) (prod ▸ mod) small
    exact clear_ b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq under
  · intro size
    obtain ⟨large,a,c,d,ap,cp,dp,ac,cd,prod,cmin,_,dmax⟩:=triple size
    have pair : 1520417≤c*d:=by
      by_contra! small
      have clear_:=PrimeFactorBound.TightTriple.all_small_middle ac cd ap.1 ap.2 cp.1 cp.2 dp.1 dp.2
        small (prod ▸ (by omega : 4578170<b)) (prod ▸ mod)
      exact clear_ b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq under
    have amin : 17≤a:=by
      by_contra! small
      exact (by decide +kernel : ∀ n:Fin 17,n.val.Prime → n.val%8≠1) ⟨a,small⟩ ap.1 ap.2
    have big:=Nat.mul_le_mul amin pair
    have aa : a≤1201:=by
      by_contra! high
      have ll:=Nat.mul_le_mul high pair
      rw [←Nat.mul_assoc,←prod] at ll
      omega
    have cc : c≤10363:=by
      by_contra! high
      have ll:=Nat.mul_le_mul (Nat.mul_le_mul amin high) (show 10364≤d by omega)
      omega
    have dd : 1234≤d:=by
      by_contra! low
      have ll:=Nat.mul_le_mul (show c≤1232 by omega) (show d≤1233 by omega)
      omega
    rw [←Nat.mul_assoc,←prod] at big
    exact ⟨big,a,c,d,ap,cp,dp,ac,cd,prod,pair,aa,cmin,cc,dd,dmax⟩
#print axioms composite_shapes
end PowerfulEuclid


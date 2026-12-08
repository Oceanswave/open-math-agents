import MixedBadApproximation
import SevenPointTangency
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection

def BadlyApproximable (x:ℝ):Prop:=∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q →
  c≤(q:ℝ)^2*|x-(p:ℝ)/q|

theorem seven_point_bad_approximation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (few:¬hasNine f)
    (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (ne:y≠x):BadlyApproximable y:=by
  obtain ⟨B,_,mix⟩:=seven_point_runs hf fx hx few half fy ne
  let C:ℝ:=(2*2^B:ℕ)
  have c1:1≤C:=by dsimp [C];exact_mod_cast (by positivity : 0<2*2^B)
  have cp:0<C:=by linarith
  refine ⟨1/C,by positivity,?_⟩
  intro p q qp
  have qr:1≤(q:ℝ):=by exact_mod_cast qp
  cases p with
  | ofNat k=>
    have h:=badly_approximable_of_mixed hf half fy mix k q qp
    change 1≤C*(q:ℝ)^2*|y-(k:ℝ)/q| at h
    apply (div_le_iff₀ cp).mpr
    change 1 ≤ (q:ℝ)^2*|y-((k:ℤ):ℝ)/q| *C
    rw [Int.cast_natCast]
    linarith only [h]
  | negSucc k=>
    have pos:0<(q:ℝ):=by positivity
    have h:(1:ℝ)/q≤y-((Int.negSucc k:ℤ):ℝ)/q:=by
      rw [Int.cast_negSucc]
      have pp:0≤(k:ℝ)/q:=by positivity
      push_cast;field_simp; nlinarith [mul_nonneg half.1.le pos.le,Nat.cast_nonneg (α:=ℝ) k]
    have g:1≤(q:ℝ)^2*|y-((Int.negSucc k:ℤ):ℝ)/q|:=by
      have u:=mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (sq_nonneg (q:ℝ))
      have cancel:(q:ℝ)^2*(1/(q:ℝ))=q:=by field_simp
      rw [cancel] at u
      exact qr.trans u
    exact ((div_le_one cp).mpr c1).trans g

theorem nine_if_not_badly_approximable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y)
    (ne:y≠x) (good:¬BadlyApproximable y):hasNine f:=by
  by_contra few
  exact good (seven_point_bad_approximation hf fx hx few half fy ne)
#print axioms seven_point_bad_approximation
#print axioms nine_if_not_badly_approximable
end MinkowskiSeparation.MixedGrowth


import RigidityThreshold
import SquaredReversalWitness
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def wideInteger (n i:ℕ):Prop :=
  let v:=mesh n i
  let X:=max v.b v.d
  let Y:=min v.b v.d
  22*X*Y+21*Y^2≤5*X^2

theorem wide_scalar {x y:ℝ} (xp:0<x) (yp:0<y):
    criticalRatio*y≤x ↔ 22*x*y+21*y^2≤5*x^2 := by
  obtain ⟨eq,big⟩:=ratio_polynomial
  have co:0<5*x+(5*criticalRatio-22)*y:=by
    have h:0<5*criticalRatio-22:=by linarith only [big]
    positivity
  have id:(x-criticalRatio*y)*(5*x+(5*criticalRatio-22)*y)
      =5*x^2-22*x*y-21*y^2:=by linear_combination -(y^2)*eq
  constructor
  · intro h;have s:=mul_nonneg (sub_nonneg.mpr h) co.le;linarith only [s,id]
  · intro h;by_contra! g
    have s:=mul_neg_of_neg_of_pos (sub_neg.mpr g) co;linarith only [s,id,h]

theorem wide_integer_iff (n i:ℕ):wideInteger n i ↔ ¬narrowRatio criticalRatio n i := by
  let b:=(mesh n i).b
  let d:=(mesh n i).d
  have bp:0<(b:ℝ):=by dsimp[b];exact_mod_cast positive n i
  have dp:0<(d:ℝ):=by dsimp[d];exact_mod_cast positive n (i+1)
  change 22*max b d*min b d+21*(min b d)^2≤5*(max b d)^2 ↔ ¬((b:ℝ)<criticalRatio*d ∧ (d:ℝ)<criticalRatio*b)
  have big:1 < criticalRatio:=by linarith only [ratio_polynomial.2]
  rcases le_total b d with h|h
  · rw [max_eq_right h,min_eq_left h]
    have bd:(b:ℝ)≤d:=by exact_mod_cast h
    have small:(b:ℝ)<criticalRatio*d:=by nlinarith only [bd,mul_pos (sub_pos.mpr big) dp]
    simp only [small,true_and,not_lt]
    rw [wide_scalar dp bp]
    exact_mod_cast Iff.rfl
  · rw [max_eq_left h,min_eq_right h]
    have db:(d:ℝ)≤b:=by exact_mod_cast h
    have small:(d:ℝ)<criticalRatio*b:=by nlinarith only [db,mul_pos (sub_pos.mpr big) bp]
    simp only [small,and_true,not_lt]
    rw [wide_scalar bp dp]
    exact_mod_cast Iff.rfl

theorem recurrent_integer_ratio {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ m u:ℕ,T < m ∧ reversedEdge m u ∧ wideInteger m u:=by
  obtain ⟨eq,big⟩:=ratio_polynomial
  obtain ⟨k,late,wide⟩:=recurrent_wide_ratio eq.le big rev T
  exact ⟨_,_,late,descent_reversed rev k,(wide_integer_iff ..).mpr wide⟩

def scoreHit (n j:ℕ):Prop:=
  let z:ℤ:=(vertex n j).2*|intGap n j|
  let M:ℤ:=2^n
  1160*z^2+352*z*M<105*M^2

theorem integer_score_hit {n i:ℕ} (rev:reversedEdge n i) (wide:wideInteger n i):
    ∃ j∈({i,i+1}:Finset ℕ),scoreHit n j := by
  let b:ℝ:=(mesh n i).b
  let d:ℝ:=(mesh n i).d
  let M:ℝ:=2^n
  let L:ℝ:=↑|intGap n i|
  let R:ℝ:=↑|intGap n (i+1)|
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  have mp:0<M:=by dsimp[M];positivity
  have lp:0≤L:=by dsimp[L];exact_mod_cast abs_nonneg (intGap n i)
  have rp:0≤R:=by dsimp[R];exact_mod_cast abs_nonneg (intGap n (i+1))
  have eq:d*L+b*R+b*d=M:=by dsimp[b,d,L,R,M];exact_mod_cast gap_budget rev
  have room:L/(b*M)+R/(d*M)<1/(b*d):=by
    field_simp
    nlinarith only [mul_pos bp dp,eq]
  have s:=critical_shape ((wide_integer_iff ..).mp wide)
  have smaller {x A:ℝ} (xp:0<x) (ap:0≤A) (h:x^2*(A/(x*M))<criticalScore):
      1160*(x*A)^2+352*(x*A)*M<105*M^2:=by
    have id:x^2*(A/(x*M))=x*A/M:=by field_simp
    have g:= (score_test (z:=x*A/M) (by positivity)).mp (id ▸ h)
    field_simp at g
    nlinarith only [g]
  rcases balanced_endpoint_bound bp dp room s with l|r
  · refine ⟨i,by simp,?_⟩
    have z:=smaller bp lp l
    dsimp[b,L,M] at z
    unfold scoreHit
    exact_mod_cast z
  · refine ⟨i+1,by simp,?_⟩
    have z:=smaller dp rp r
    dsimp[d,R,M] at z
    unfold scoreHit
    exact_mod_cast z

#print axioms wide_integer_iff
#print axioms recurrent_integer_ratio
#print axioms integer_score_hit
end MinkowskiSeparation.MixedGrowth.Chords


import ContactRepeatTest
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def err (α : ℝ) (q : ℕ) (p : ℤ) : ℝ := q*α-p

structure Pair (α : ℝ) where
  q : ℕ
  r : ℕ
  p : ℤ
  b : ℤ
  positive : 0 < q
  ascending : q < r
  unit : (q:ℤ)*b-(r:ℤ)*p=1 ∨ (q:ℤ)*b-(r:ℤ)*p= -1
  opposite : err α q p * err α r b < 0
  shrinking : |err α r b| < |err α q p|
  small : |err α q p| < 1

namespace Pair
variable {α : ℝ}
noncomputable def coefficient (v : Pair α) : ℕ := ⌊|err α v.q v.p|/|err α v.r v.b|⌋₊

theorem right_ne (v : Pair α) : err α v.r v.b ≠ 0 := by
  intro eq
  have h:=v.opposite
  rw [eq,mul_zero] at h
  exact lt_irrefl _ h

theorem coeff_pos (v : Pair α) : 1 ≤ v.coefficient := by
  unfold coefficient
  have h: (1:ℝ) ≤ |err α v.q v.p|/|err α v.r v.b| := (one_le_div (abs_pos.mpr v.right_ne)).mpr v.shrinking.le
  exact (Nat.le_floor (by simpa using h))

theorem error_combination (v : Pair α) (a : ℕ) :
    err α (v.q+a*v.r) (v.p+(a:ℤ)*v.b)=err α v.q v.p+a*err α v.r v.b := by
  unfold err
  push_cast
  ring

theorem residual (v : Pair α) :
    let a:=v.coefficient
    let x:=err α v.q v.p
    let y:=err α v.r v.b
    (|x+a*y|=|x|-(a:ℝ)*|y|) ∧ |x+a*y| < |y| ∧ (x+a*y)*y ≤ 0 := by
  let a:=v.coefficient
  let x:=err α v.q v.p
  let y:=err α v.r v.b
  have yp:0 < |y|:=abs_pos.mpr v.right_ne
  have g:(a:ℝ) ≤ |x|/|y|:=Nat.floor_le (div_nonneg (abs_nonneg _) yp.le)
  have h:|x|/|y| < (a:ℝ)+1:=Nat.lt_floor_add_one _
  have lo:=(le_div_iff₀ yp).mp g
  have hi:=(div_lt_iff₀ yp).mp h
  change |x+a*y|=|x|-(a:ℝ)*|y| ∧ |x+a*y| < |y| ∧ (x+a*y)*y ≤ 0
  rcases mul_neg_iff.mp v.opposite with ⟨xp,yn⟩|⟨xn,yp_⟩
  · change 0 < x at xp;change y < 0 at yn
    rw [abs_of_pos xp,abs_of_neg yn] at lo hi ⊢
    have s:0 ≤ x+a*y:=by linarith only [lo]
    rw [abs_of_nonneg s]
    exact ⟨by ring,by linarith only [hi],mul_nonpos_of_nonneg_of_nonpos s yn.le⟩
  · change x < 0 at xn;change 0 < y at yp_
    rw [abs_of_neg xn,abs_of_pos yp_] at lo hi ⊢
    have s:x+a*y ≤ 0:=by linarith only [lo]
    rw [abs_of_nonpos s]
    exact ⟨by ring,by linarith only [hi],mul_nonpos_of_nonpos_of_nonneg s yp_.le⟩

theorem nonzero_error (irr : Irrational α) {q : ℕ} (qp : 0 < q) (p : ℤ) :
    err α q p ≠ 0 := by
  intro zero
  apply irr.ne_rational p q
  rw [Int.cast_natCast]
  apply (eq_div_iff (by exact_mod_cast qp.ne' : (q:ℝ) ≠ 0)).mpr
  unfold err at zero
  linarith only [zero]

noncomputable def next (irr : Irrational α) (v : Pair α) : Pair α := by
  let a:=v.coefficient
  have ap:1 ≤ a:=v.coeff_pos
  have mul:v.r ≤ a*v.r:=by simpa only [one_mul] using Nat.mul_le_mul_right v.r ap
  have big:v.r < v.q+a*v.r:=by have t:=v.positive;omega
  refine ⟨v.r,v.q+a*v.r,v.b,v.p+(a:ℤ)*v.b,v.positive.trans v.ascending,big,?_,?_,?_,v.shrinking.trans v.small⟩
  · push_cast
    rcases v.unit with h|h
    · right;linear_combination -h
    · left;linear_combination -h
  · rw [error_combination]
    have hp:=nonzero_error irr ((v.positive.trans v.ascending).trans big) (v.p+(a:ℤ)*v.b)
    rw [error_combination] at hp
    have le:=v.residual.2.2
    rw [mul_comm]
    exact lt_of_le_of_ne le (mul_ne_zero hp v.right_ne)
  · rw [error_combination]
    exact v.residual.2.1

noncomputable def start (lo : 1/6 < α) (hi : α < 1/5) : Pair α := by
  refine ⟨1,5,0,1,by decide,by decide,by decide,?_,?_,?_⟩
  all_goals norm_num [err]
  · exact mul_neg_of_pos_of_neg (by linarith only [lo]) (by linarith only [hi])
  · rw [abs_of_neg (by linarith only [hi]),abs_of_pos (by linarith only [lo])]
    linarith only [lo]
  · rw [abs_of_pos (by linarith only [lo])];linarith only [hi]

noncomputable def chain (irr : Irrational α) (lo : 1/6 < α) (hi : α < 1/5) : ℕ → Pair α
  | 0 => start lo hi
  | k+1 => (chain irr lo hi k).next irr

#print axioms next
end Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


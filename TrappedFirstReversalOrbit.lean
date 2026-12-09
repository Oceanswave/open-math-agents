import DyadicAnchorCoordinates
import DescendingFixedPoint
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem window_at_six {b h:ℕ} (win:inner b h) (s:Bool)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)):edgeAt b h s 6:=by
  have upper:θ b h s+6<55/8:=by linarith only [box.angleHigh]
  have small:z b h s+mass b h/64<(1/8:ℝ)+(63/50)/64:=by linarith only [box.dispHigh,box.massHigh]
  have tp:0<θ b h s+6:=by linarith only [box.angleLow]
  have v:=mul_lt_mul_of_pos_left small tp
  have u:=mul_lt_mul_of_pos_right upper (by norm_num : (0:ℝ)<1/8+(63/50)/64)
  have step:(θ b h s+6)*(z b h s+mass b h/64)<1:=by linarith only [v,u]
  have E:fanError (θ b h s) (z b h s) (mass b h) 6<0:=by
    unfold fanError;norm_num only [Nat.cast_ofNat,show (2:ℝ)^6=64 by norm_num]
    nlinarith only [mul_pos tp (sub_pos.mpr step)]
  rw [fan_error_eq win] at E
  have neg:=neg_of_mul_neg_right E (sq_nonneg _)
  rw [neighbor_sign win] at neg
  have pos:0<signedDisp b h s:=by
    have zpos:0<z b h s:=by linarith only [box.dispLow]
    exact pos_of_mul_pos_right zpos (sq_nonneg _)
  exact (edgeAt_iff win s _).mpr ⟨pos,by linarith only [neg]⟩

theorem position_in_fan {x:ℝ} (b h t:ℕ) (s:Bool):
    x∈Bisection.cell (level b+t) (if s then 2^t*anchor h else 2^t*anchor h-1) ↔
    0≤orient s*((2:ℝ)^level b*x-anchor h) ∧ orient s*((2:ℝ)^level b*x-anchor h)≤1/(2:ℝ)^t:=by
  have T:0<(2:ℝ)^t:=by positivity
  have N:0<(2:ℝ)^level b:=by positivity
  have pos:0<(2:ℕ)^t*anchor h:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp [anchor];omega)
  cases s <;> simp only [Bisection.cell,Set.mem_Icc,Bool.false_eq_true,if_false,if_true,orient,Nat.cast_sub pos,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_add,one_mul,neg_one_mul,sub_add_cancel]
  all_goals rw [div_le_iff₀ (mul_pos N T),le_div_iff₀ (mul_pos N T),le_div_iff₀ T]
  all_goals constructor <;> rintro ⟨a,d⟩ <;> constructor 
  all_goals first | nlinarith only [a,d] | apply (mul_nonneg_iff_of_pos_right T).mp; nlinarith only [a,d] | nlinarith only [mul_nonneg a T.le]

theorem dyadic_orbit_trapped {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} (s:Bool)
    (edge:edgeAt b h s 6) (k:ℕ):
    0≤orient s*((2:ℝ)^level b*(f^[k]) (ordinate b h)-anchor h) ∧
    orient s*((2:ℝ)^level b*(f^[k]) (ordinate b h)-anchor h)≤1/64:=by
  rw [show (64:ℝ)=2^(6:ℕ) by norm_num,←position_in_fan]
  induction k with
  | zero=>
    rw [Function.iterate_zero_apply,position_in_fan]
    have E:(2:ℝ)^level b*ordinate b h=anchor h:=by unfold ordinate;field_simp
    rw [E,sub_self,mul_zero];norm_num
  | succ k ih=>rw [Function.iterate_succ_apply'];exact (reversed_cell_images hf edge ih).2.2

theorem trapped_anchor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (fl:floorBound (49/400)) (rev:reversedRow):
    ∃b h:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s 4 ∧ edgeAt b h s 6 ∧
      ParameterBox (θ b h s) (z b h s) (mass b h) ∧
      (1/256≤(2:ℝ)^level b*|f (ordinate b h)-ordinate b h| ∧
      (2:ℝ)^level b*|f (ordinate b h)-ordinate b h|<1/128) ∧
      ∀k:ℕ,0≤orient s*((2:ℝ)^level b*(f^[k]) (ordinate b h)-anchor h) ∧
      orient s*((2:ℝ)^level b*(f^[k]) (ordinate b h)-anchor h)≤1/64:=by
  obtain ⟨b,h,s,w,E,_,_,box⟩:=boxed_first_reversal fl rev
  have B:=window_at_six w s box
  have pos:0<z b h s:=by linarith only [box.dispLow]
  refine ⟨b,h,s,w,E,B,box,⟨?_,?_⟩,dyadic_orbit_trapped hf s B⟩
  · apply le_of_not_gt;intro lt
    have H:=(coordinate_gap hf w s pos 8).mp (by norm_num at lt ⊢;exact lt)
    norm_num only [Nat.cast_ofNat] at H
    have t:=mul_le_mul box.dispLow (add_le_add_right box.angleLow 8) (by linarith only [box.angleLow]) (by linarith only [box.dispLow] : 0≤z b h s)
    nlinarith only [t,H]
  · have H:=mul_le_mul box.dispHigh.le (show θ b h s+7≤6993/8192+7 by linarith only [box.angleHigh]) (by linarith only [box.angleLow]) (by norm_num : (0:ℝ)≤1/8)
    have v: z b h s*(θ b h s+7)<1:=by linarith only [H]
    have K:=(coordinate_gap hf w s pos 7).mpr (by simpa using v)
    norm_num at K ⊢;exact K
#print axioms window_at_six
#print axioms dyadic_orbit_trapped
#print axioms trapped_anchor
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

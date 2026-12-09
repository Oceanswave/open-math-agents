import CalibratedBarrierEnvelope
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.seed_margin from RationalBarrier
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

private theorem scaled_change {S Q a b v:ℝ} (sp:0<S)
    (eq:S*|a-b|=v) : Q*|a-b|=(Q/S)*v:=by rw [←eq];field_simp

theorem oriented_barrier {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i p q:ℕ}
    (fit:i+2≤2^n) (center:point n (i+1)=(p:ℝ)/q) (denom:den n (i+1)=q)
    (ld:den n i≤q) (rd:den n (i+2)≤q) (large:12<q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    {v:ℝ} (pos:0<v) (unit:v≤1)
    (barrier:let r:ℝ:=(p:ℝ)/q
             let d:ℝ:=if r<f r then den n (i+2) else den n i
             (q:ℝ)^2*|f r-r|+((q:ℝ)^2/2^n)*f (v/(1-v*d/q+v))<v):
    ∃S:Finset ℝ,S.card=9 ∧ ∀t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t := by
  let r:ℝ:=(p:ℝ)/q
  let Q:ℝ:=(q:ℝ)^2
  have Qp:0<Q:=sq_pos_of_pos (by exact_mod_cast (show 0<q by omega))
  let δ:=v/Q
  have dp:0<δ:=div_pos pos Qp
  have E:Q*δ=v:=by dsimp only [δ];field_simp
  have S:0<(2:ℝ)^n:=by positivity
  have ir:f r≠r:=by
    intro fx
    apply (Orbit.left_irrational hf ⟨lt_trans (by norm_num) win.1,win.2.trans (by norm_num)⟩ fx)
    exact ⟨(p:ℚ)/(q:ℚ),by simp⟩
  have nine {a b:ℝ} (lo:5/12<a) (ord:a<b) (hi:b<3/7) (A:a<f a) (B:f b<b) : ∃S:Finset ℝ,S.card=9 ∧ ∀t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t := by
    obtain ⟨x,y,z,hx,xy,yz,hz,fx,fy,fz⟩:=Bisection.FanDecision.three_lower_of_reversal hf lo ord hi A B
    exact Bisection.FanDecision.nine_of_three hf hx xy yz hz fx fy fz
  by_cases up:r<f r
  · let y:=r+δ
    have Y:r<y:=by dsimp only [y];linarith only [dp]
    have G:Q*|y-r|=v:=by rw [abs_of_pos (sub_pos.mpr Y)];dsimp only [y];rwa [add_sub_cancel_left]
    have R:=endpoint_displacement_exact hf fit (denom ▸ ld) (denom ▸ rd) y (by rw [denom,center];exact G.le.trans unit)
    simp only [denom,center,show (p:ℝ)/q=r by rfl,if_pos Y.le] at R
    have eq:Q*|f y-f r|=(Q/(2:ℝ)^n)*f (v/(1-v*(den n (i+2):ℝ)/q+v)):=by
      apply scaled_change S
      change (2:ℝ)^n*|f y-f r|=f ((Q*|y-r|)/(1-(Q*|y-r|)*(den n (i+2):ℝ)/q+Q*|y-r|)) at R
      simpa only [G] using R
    change Q*|f r-r|+(Q/2^n)*f (v/(1-v*(if r<f r then (den n (i+2):ℝ) else den n i)/q+v))<v at barrier
    rw [if_pos up,←eq,abs_of_pos (sub_pos.mpr up)] at barrier
    have ub:=mul_le_mul_of_nonneg_left (le_abs_self (f y-f r)) Qp.le
    have below:f y<y:=by
      apply (mul_lt_mul_iff_right₀ Qp).mp
      dsimp only [y]
      nlinarith only [ub,barrier,E]
    exact nine win.1 Y (MinkowskiSeparation.MixedGrowth.Chords.BirthFan.seed_margin large win (G.le.trans unit)).2 up below
  · have down:f r<r:=lt_of_le_of_ne (le_of_not_gt up) ir
    let y:=r-δ
    have Y:y<r:=by dsimp only [y];linarith only [dp]
    have G:Q*|y-r|=v:=by rw [abs_of_neg (sub_neg.mpr Y)];dsimp only [y];rw [show -(r-δ-r)=δ by ring,E]
    have R:=endpoint_displacement_exact hf fit (denom ▸ ld) (denom ▸ rd) y (by rw [denom,center];exact G.le.trans unit)
    simp only [denom,center,show (p:ℝ)/q=r by rfl,if_neg (not_le_of_gt Y)] at R
    have eq:Q*|f y-f r|=(Q/(2:ℝ)^n)*f (v/(1-v*(den n i:ℝ)/q+v)):=by
      apply scaled_change S
      change (2:ℝ)^n*|f y-f r|=f ((Q*|y-r|)/(1-(Q*|y-r|)*(den n i:ℝ)/q+Q*|y-r|)) at R
      simpa only [G] using R
    change Q*|f r-r|+(Q/2^n)*f (v/(1-v*(if r<f r then (den n (i+2):ℝ) else den n i)/q+v))<v at barrier
    rw [if_neg up,←eq,abs_of_neg (sub_neg.mpr down)] at barrier
    have ub:=mul_le_mul_of_nonneg_left (neg_le_abs (f y-f r)) Qp.le
    have above:y<f y:=by
      apply (mul_lt_mul_iff_right₀ Qp).mp
      dsimp only [y]
      nlinarith only [ub,barrier,E]
    exact nine (MinkowskiSeparation.MixedGrowth.Chords.BirthFan.seed_margin large win (G.le.trans unit)).1 Y win.2 above down

#print axioms oriented_barrier
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

import CalibratedDyadicReturn
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem endpoint_modulus_le {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2≤2^n) (ld:den n i ≤ den n (i+1)) (rd:den n (i+2) ≤ den n (i+1))
    (x:ℝ) {v:ℝ} (close:(den n (i+1):ℝ)^2*|x-point n (i+1)|≤v) (hi:v≤1) :
    (2:ℝ)^n*|f x-f (point n (i+1))|≤f v := by
  let q:ℝ:=den n (i+1)
  let t:=q^2*|x-point n (i+1)|
  let d:ℝ:=if point n (i+1)≤x then den n (i+2) else den n i
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  have dp:0≤d:=by dsimp only [d];split <;> positivity
  have dq:d≤q:=by dsimp only [d,q];split <;> first | exact_mod_cast rd | exact_mod_cast ld
  have tp:0≤t:=by dsimp [t];positivity
  have tv:t≤v:=close
  have E:=endpoint_displacement_exact hf fit ld rd x (tv.trans hi)
  change (2:ℝ)^n*|f x-f (point n (i+1))|=f (t/(1-t*d/q+t)) at E
  have td:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
  have one:1≤1-t*d/q+t:=by linarith only [td]
  have pos:0<1-t*d/q+t:=zero_lt_one.trans_le one
  have tail:t/(1-t*d/q+t)≤t:=(div_le_iff₀ pos).mpr (by nlinarith only [mul_le_mul_of_nonneg_left one tp])
  rw [E]
  exact Orbit.increasing hf ⟨div_nonneg tp pos.le,tail.trans (tv.trans hi)⟩ ⟨tp.trans tv,hi⟩ (tail.trans tv)

namespace Chords.BirthFan
private theorem seed_margin {p q : ℕ} {y : ℝ} (large : 12 < q)
    (win : (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)) (gap : (q:ℝ)^2*|y-(p:ℝ)/q| ≤ 1) :
    y∈Ioo (5/12:ℝ) (3/7) := by
  have qr:0 < (q:ℝ):=by exact_mod_cast (by omega : 0 < q)
  have Q:(12:ℝ) < q:=by exact_mod_cast large
  have left:5*q < 12*p:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) qr).mp win.1] : (5:ℝ)*q < 12*p)
  have right:7*p < 3*q:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ qr (by norm_num : (0:ℝ) < 7)).mp win.2] : (7:ℝ)*p < 3*q)
  have L:(5:ℝ)*q+1 ≤ 12*p:=by exact_mod_cast (by omega : 5*q+1 ≤ 12*p)
  have R:(7:ℝ)*p+1 ≤ 3*q:=by exact_mod_cast (by omega : 7*p+1 ≤ 3*q)
  have near:|y-(p:ℝ)/q| < 1/(12*q):=by
    have first:|y-(p:ℝ)/q| ≤ 1/(q:ℝ)^2:=(le_div_iff₀ (by positivity)).mpr (by linarith only [gap])
    apply first.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [mul_lt_mul_of_pos_right Q qr]
  have err:=abs_lt.mp near
  have e:(p:ℝ)/q*q=p:=div_mul_cancel₀ _ qr.ne'
  have e':1/(12*(q:ℝ))*(12*q)=1:=div_mul_cancel₀ _ (by positivity)
  have vl:=mul_lt_mul_of_pos_right err.1 (show 0 < 12*(q:ℝ) by positivity)
  have vr:=mul_lt_mul_of_pos_right err.2 (show 0 < 12*(q:ℝ) by positivity)
  constructor
  · apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 12)).mpr
    apply (mul_lt_mul_iff_left₀ qr).mp
    nlinarith only [vl,L,e,e']
  · apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 7)).mpr
    apply (mul_lt_mul_iff_left₀ qr).mp
    nlinarith only [vr,R,e,e']

theorem traps_at_scale {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i p q:ℕ}
    (fit:i+2≤2^n) (center:point n (i+1)=(p:ℝ)/q) (denom:den n (i+1)=q)
    (ld:den n i≤q) (rd:den n (i+2)≤q) {v:ℝ} (unit:v≤1)
    (z:ℝ) (within:(q:ℝ)^2*|z-(p:ℝ)/q|≤v) :
    (q:ℝ)^2*|f z-(p:ℝ)/q| ≤
      (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|+((q:ℝ)^2/2^n)*f v := by
  have S:0<(2:ℝ)^n:=by positivity
  have B:=endpoint_modulus_le hf fit (denom ▸ ld) (denom ▸ rd) z (v:=v) (by rwa [denom,center]) unit
  rw [center] at B
  have low:=abs_sub_le (f z) (f ((p:ℝ)/q)) ((p:ℝ)/q)
  have Q:0≤(q:ℝ)^2:=sq_nonneg _
  have D:|f z-f ((p:ℝ)/q)|≤f v/2^n:=(le_div_iff₀ S).mpr (by linarith only [B])
  have A:=mul_le_mul_of_nonneg_left (low.trans (add_le_add D (le_refl _))) Q
  calc
    _ ≤ _ := A
    _ = _ := by ring

theorem nine_of_barrier {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i p q:ℕ}
    (fit:i+2≤2^n) (center:point n (i+1)=(p:ℝ)/q) (denom:den n (i+1)=q)
    (ld:den n i≤q) (rd:den n (i+2)≤q) (large:12<q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    {v:ℝ} (pos:0<v) (unit:v≤1)
    (barrier:(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|+((q:ℝ)^2/2^n)*f v < v) :
    ∃S:Finset ℝ,S.card=9 ∧ ∀t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t := by
  let x:ℝ:=(p:ℝ)/q
  let δ:=v/(q:ℝ)^2
  have Q:0<(q:ℝ)^2:=by exact sq_pos_of_pos (by exact_mod_cast (by omega : 0<q))
  have dp:0<δ:=div_pos pos Q
  have E:(q:ℝ)^2*δ=v:=by dsimp only [δ];field_simp
  have L:(q:ℝ)^2*|x-δ-x|=v:=by rw [show x-δ-x= -δ by ring,abs_neg,abs_of_pos dp,E]
  have R:(q:ℝ)^2*|x+δ-x|=v:=by rw [add_sub_cancel_left,abs_of_pos dp,E]
  have band (z:ℝ) (e:(q:ℝ)^2*|z-x|=v): |f z-x|<δ:=by
    have h:=(traps_at_scale hf fit center denom ld rd unit z e.le).trans_lt barrier
    apply (lt_div_iff₀ Q).mpr
    linarith only [h]
  have sl:=seed_margin large win (L.le.trans unit)
  have sr:=seed_margin large win (R.le.trans unit)
  obtain ⟨x₁,x₂,x₃,h₁,h₂,h₃,h₄,f₁,f₂,f₃⟩:=
    Bisection.FanDecision.three_lower_of_reversal hf sl.1 (by linarith only [dp] : x-δ<x+δ) sr.2
      (by linarith only [(abs_lt.mp (band _ L)).1]) (by linarith only [(abs_lt.mp (band _ R)).2])
  exact Bisection.FanDecision.nine_of_three hf h₁ h₂ h₃ h₄ f₁ f₂ f₃

#print axioms traps_at_scale
#print axioms nine_of_barrier
end Chords.BirthFan
end MinkowskiSeparation.MixedGrowth

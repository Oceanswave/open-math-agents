import EffectiveExceptionalPoints
import ExtremalOuterSigns
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem witness_of_step_image {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):
    ∃ i N:ℕ,integerWitness i (2^N):=by
  obtain ⟨p,q,pp,pq,cop,win,small,err⟩:=nearby_code_of_liouville hf half fx li
  let r:ℝ:=(p:ℝ)/q
  have Q:0 < (q:ℝ):=by exact_mod_cast pp.trans pq
  have lc:5*q<12*p:=by
    have w:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) Q).mp win.1
    rw [mul_comm (p:ℝ) 12] at w;exact_mod_cast w
  have uc:7*p<3*q:=by
    have w:=(div_lt_div_iff₀ Q (by norm_num : (0:ℝ)<7)).mp win.2
    rw [mul_comm (p:ℝ) 7] at w;exact_mod_cast w
  have eight:8≤q:=by omega
  have cube:(512:ℝ)≤(q:ℝ)^3:=by
    simpa only [show (8:ℝ)^3=512 by norm_num] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) (by exact_mod_cast eight : (8:ℝ)≤q) 3)
  have small1:|f r-r|<1/2000:=small.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith only [cube]))
  have err1:|x-r|<1/2000:=err.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith only [cube]))
  obtain ⟨l,u⟩:=Bisection.mem_cell.mp (lower_seed hf half fx)
  norm_num [CenterGrowth.Located] at l u
  obtain ⟨sl,su⟩:=abs_lt.mp small1
  obtain ⟨el,eu⟩:=abs_lt.mp err1
  have target:f r∈Ioo (5/12:ℝ) (3/7):=⟨by linarith only [l,sl,eu],by linarith only [u,su,el]⟩
  obtain ⟨i,N,ip,im,ic,_,value,_,flat⟩:=image_chart hf pp pq cop (show r=(p:ℝ)/q from rfl) 0
  have unit:f r∈Icc (0:ℝ) 1:=⟨by linarith [target.1],by linarith [target.2]⟩
  have gap:|f (f r)-f r|<1/(8*((2:ℝ)^N)^4):=(flat (f r) unit small).1
  have P:0<(2:ℝ)^N:=by positivity
  have one:(1:ℝ)≤2^N:=one_le_pow₀ (by norm_num)
  have gap3:|f (f r)-f r|<1/(8*((2:ℝ)^N)^3):=gap.trans_le (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 3≤4)) (by norm_num)))
  rw [value] at target gap3
  obtain ⟨A,B⟩:=target
  have lft:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) P).mp A
  have rgt:=(div_lt_div_iff₀ P (by norm_num : (0:ℝ)<7)).mp B
  rw [mul_comm (i:ℝ) 12] at lft
  rw [mul_comm (i:ℝ) 7] at rgt
  refine ⟨i,N,ip,im,ic,by exact_mod_cast lft,by exact_mod_cast rgt,
    (MinkowskiSeparation.MixedGrowth.integer_gap hf ip im).mpr ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using gap3

theorem dyadic_witness_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ↔ ∃ i N:ℕ,integerWitness i (2^N):=by
  constructor
  · rintro ⟨x,half,fx,li⟩;exact witness_of_step_image hf half fx li
  · rintro ⟨i,N,w⟩;exact (integer_witness_iff hf).mpr ⟨i,2^N,w⟩

#print axioms witness_of_step_image
#print axioms dyadic_witness_iff
end MinkowskiSeparation.MixedGrowth


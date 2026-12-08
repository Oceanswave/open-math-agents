import IntegerDyadicFans
import ExceptionalWitnessHeight
import TenMillionFarey
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
open private MinkowskiSeparation.MixedGrowth.witness_data from EffectiveExceptionalPoints
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem witness_near_root {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p n:ℕ} (w:integerWitness p (2^n)):
    ∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ |x-(p:ℝ)/2^n|<1/(2:ℝ)^(3*n+2):=by
  obtain ⟨win,step⟩:=MinkowskiSeparation.MixedGrowth.witness_data hf w
  obtain ⟨x,hx,fx,_,_,near⟩:=exceptional_limit hf win step
  have tiny:=(MinkowskiSeparation.MixedGrowth.integer_gap hf w.1 w.2.1).mp w.2.2.2.2.2
  have close:=near 0
  simp only [Function.iterate_zero,Function.id_def,Nat.cast_pow,Nat.cast_ofNat] at close tiny
  refine ⟨x,hx,fx,close.trans_lt ((mul_lt_mul_of_pos_left tiny (by norm_num : (0:ℝ)<2)).trans_eq ?_)⟩
  rw [pow_add,Nat.mul_comm 3 n,pow_mul];ring

theorem prefix_excludes_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p n H s J:ℕ}
    (w:integerWitness p (2^n)) (coarse:n+s≤H) (accuracy:H≤3*n+2)
    (digits:∀ x∈Ioo (0:ℝ) (1/2),f x=x → address x H=J)
    (lo:¬2^s∣J) (hi:¬2^s∣J+1):False:=by
  obtain ⟨x,hx,fx,near⟩:=witness_near_root hf w
  obtain ⟨A,B⟩:=cell_address hx.1.le H
  rw [digits x hx fx] at A B
  let v:=p*2^(H-n)
  have scale:(2:ℝ)^H*((p:ℝ)/2^n)=(v:ℝ):=by
    have sum:n+(H-n)=H:=by omega
    dsimp only [v];push_cast
    nth_rw 1 [←sum,pow_add];field_simp
  have pos:0 < (2:ℝ)^H:=by positivity
  have close:|2^H*x-(v:ℝ)|<1:=by
    rw [←scale,←mul_sub,abs_mul,abs_of_pos pos]
    have inv:1/(2:ℝ)^(3*n+2)≤1/(2:ℝ)^H:=one_div_le_one_div_of_le pos (pow_le_pow_right₀ (by norm_num) accuracy)
    have h:=(lt_div_iff₀ pos).mp (near.trans_le inv)
    linarith only [h,mul_comm ((2:ℝ)^H) |x-(p:ℝ)/2^n|]
  have note:=abs_lt.mp close
  have lower:J≤v:=by
    by_contra! below
    have z:(v:ℝ)+1≤J:=by exact_mod_cast below
    linarith only [A,note.2,z]
  have upper:v≤J+1:=by
    by_contra! above
    have z:(J:ℝ)+2≤v:=by exact_mod_cast (show J+2≤v from above)
    linarith only [B,note.1,z]
  have d:2^s∣v:=by
    dsimp only [v]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : s≤H-n)) _
  rcases (show v=J ∨ v=J+1 by omega) with e|e
  · exact lo (e ▸ d)
  · exact hi (e ▸ d)

set_option maxHeartbeats 0 in
theorem fan_depth_exceeds_eleven_million {n i:ℕ} (w:dyadicFanTest n i):11432462<n:=by
  let hf:=MinkowskiConstruction.exists_question
  have code:=(fan_test_iff n i).mp w
  have low:=exceptional_witness_height hf code
  have previous:5716233<n:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp low
  by_contra! small
  exact prefix_excludes_witness (H:=11432464) (s:=2) hf code (by omega) (by omega)
    (fun x hx fx=>lower_forced_digits_ten hf hx fx) (by decide +kernel) (by decide +kernel)

#print axioms prefix_excludes_witness
#print axioms fan_depth_exceeds_eleven_million
end MinkowskiSeparation.MixedGrowth


import RunPeriodPrefixes
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set

theorem threshold_formula:runThreshold=2-3*Real.log 2/Real.log (2+Real.sqrt 3):=by
  have eq:=congrArg Real.log root_six
  rw [Real.log_pow] at eq
  norm_num only [Nat.cast_ofNat] at eq
  change runThreshold=2-3*Real.log 2/Real.log lambda
  rw [←eq,runThreshold]
  field_simp [log_positive.ne'] <;> ring

theorem threshold_bounds:(421/1000:ℝ)<runThreshold ∧ runThreshold≤8/19:=by
  have lp:0<lambda:=by unfold lambda;positivity
  have pos:0<Real.log lambda:=Real.log_pos (by unfold lambda;linarith only [Real.sqrt_nonneg 3])
  have lo:(373205/100000:ℝ)≤lambda:=by
    unfold lambda;nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have cert:(2:ℚ)^3000<(373205/100000:ℚ)^1579:=by decide +kernel
  have num:(2:ℝ)^3000<(373205/100000:ℝ)^1579:=by
    have z:=Rat.cast_lt (K:=ℝ) |>.mpr cert
    push_cast at z
    exact z
  have low:=Real.log_lt_log (by positivity) (num.trans_le (pow_le_pow_left₀ (by norm_num) lo 1579))
  have high:=Real.log_le_log (pow_pos lp 10) lambda_ten
  rw [Real.log_pow,Real.log_pow] at low high
  norm_num only [Nat.cast_ofNat] at low high
  rw [threshold_formula]
  change _<2-3*Real.log 2/Real.log lambda ∧ 2-3*Real.log 2/Real.log lambda≤_
  constructor
  · apply lt_sub_comm.mp
    apply (div_lt_iff₀ pos).mpr
    linarith only [low]
  · apply sub_le_comm.mp
    apply (le_div_iff₀ pos).mpr
    linarith only [high]

theorem five_of_sharp_deficit (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → ∀ C:ℝ,∃ n:ℕ,(constantWindows x n:ℝ)+C<runThreshold*(n:ℝ)):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_signed_covers.mpr
  intro f hf
  apply (unique_iff_signed_covers hf).mp
  rintro ⟨a,wa,b,wb,ab,fa,fb⟩
  have half {v:ℝ} (hv:v∈Ioo (5/12:ℝ) (3/7)):v∈Ioo (0:ℝ) (1/2):=⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨x,mem,fx,C,all_⟩:=sharp_binary_witness hf (half wa) (half wb) ab fa fb
  obtain ⟨n,low⟩:=each f hf x ⟨wa.1.trans_le mem.1,mem.2.trans_lt wb.2⟩ fx C
  exact (not_lt_of_ge (all_ n)) low

#print axioms root_six
#print axioms exact_slopes
#print axioms exact_one_run
#print axioms sharp_lower
#print axioms extremal_upper
#print axioms optimal_rate
#print axioms log_budget
#print axioms sharp_binary_witness
#print axioms threshold_formula
#print axioms threshold_bounds
#print axioms five_of_sharp_deficit
#print axioms periodic_bound
#print axioms near_example
#print axioms example_all_prefixes
end MinkowskiSeparation.RunGrowth.Continuant


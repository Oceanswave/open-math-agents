import SturmianContactCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

/-- Sparsely delayed mechanical factors, as obtained when the cutoff divided by the factor length tends to zero. -/
def longPatches (s : ℕ → Bool) : Prop := ∀ D : ℕ, ∃ T C : ℕ,
    402*T+1200+2*D ≤ C ∧ ∃ α β : ℝ, ∃ flip : Bool, Irrational α ∧ 0 < α ∧ α < 1 ∧
    ∀ i : ℕ, i < 400*(C+3) → s (T+i)=(if flip then !(digit α β i) else digit α β i)

theorem large_ratio_repeat {s : ℕ → Bool} (many : longPatches s) (D : ℕ) :
    ∃ a b t : ℕ, a < b ∧ 201*b+D ≤ 200*t ∧ block s a t=block s b t := by
  obtain ⟨T,C,margin,α,β,flip,irr,lo,hi,h⟩:=many D
  obtain ⟨a,b,t,lt,fit,large,eq⟩:=all_slopes_repeat irr lo hi β C
  refine ⟨T+a,T+b,t,by omega,by omega,?_⟩
  cases flip
  · simp only [Bool.false_eq_true,if_false] at h
    rw [transfer_block h a t (by omega),transfer_block h b t fit,eq]
  · simp only [if_true] at h
    rw [transfer_block h a t (by omega),transfer_block h b t fit]
    have l:=flipped_block (digit α β) a t
    have r:=flipped_block (digit α β) b t
    omega

def scaledRepeats (s : ℕ → Bool) : Prop := ∀ D : ℕ,
    ∃ a b t : ℕ, a < b ∧ 201*b+D ≤ 200*t ∧ block s a t=block s b t

theorem weighted_of_repeats {x : ℝ} (xp : 0 ≤ x) (many : scaledRepeats (bit x)) (D : ℕ) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧
      (q:ℝ)*((q:ℝ)^2*|x-(p:ℝ)/q|)^200 < 1/(2:ℝ)^D := by
  obtain ⟨a,b,t,lt,margin,eq⟩:=many D
  obtain ⟨p,q,qp,qeq,bound⟩:=repeating_rational xp lt eq
  have qu:(q:ℝ) ≤ 2^b:=by exact_mod_cast (qeq ▸ Nat.sub_le (2^b) (2^a) : q ≤ 2^b)
  have nonneg:0 ≤ (q:ℝ)^2*|x-(p:ℝ)/q|:=mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have raised:=pow_lt_pow_left₀ bound nonneg (by decide : (200:ℕ)≠0)
  have weighted:=mul_lt_mul_of_pos_left raised (by exact_mod_cast qp : 0 < (q:ℝ))
  have cap:=mul_le_mul_of_nonneg_right qu (show 0 ≤ ((2:ℝ)^b/2^t)^200 by positivity)
  refine ⟨p,q,qp,weighted.trans_le (cap.trans ?_)⟩
  rw [div_pow,←pow_mul,←pow_mul,mul_div_assoc',←pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem weighted_approximation {x : ℝ} (xp : 0 ≤ x) (many : longPatches (bit x)) (D : ℕ) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧
      (q:ℝ)*((q:ℝ)^2*|x-(p:ℝ)/q|)^200 < 1/(2:ℝ)^D :=
  weighted_of_repeats xp (large_ratio_repeat many) D

#print axioms large_ratio_repeat
#print axioms weighted_approximation
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


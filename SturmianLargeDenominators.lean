import SturmianApproximationExponent
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

theorem integer_gap {x : ℝ} (off : ∀ n : ℤ, x≠n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, c ≤ |x-n| := by
  let a:=⌊x⌋
  have l:(a:ℝ) < x:=(Int.floor_le x).lt_of_ne (off a).symm
  have r:x < (a:ℝ)+1:=Int.lt_floor_add_one x
  refine ⟨min (x-a) (a+1-x),lt_min (sub_pos.mpr l) (sub_pos.mpr r),?_⟩
  intro n
  by_cases h:n ≤ a
  · have nr:(n:ℝ) ≤ a:=by exact_mod_cast h
    exact (min_le_left ..).trans ((by linarith only [nr] : x-(a:ℝ) ≤ x-n).trans (le_abs_self _))
  · have nr:(a:ℝ)+1 ≤ n:=by exact_mod_cast (by omega : a+1 ≤ n)
    exact (min_le_right ..).trans ((by linarith only [nr] : (a:ℝ)+1-x ≤ -(x-n)).trans (neg_le_abs _))

theorem finite_gaps {x : ℝ} (irr : Irrational x) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → q ≤ B → ∀ p : ℤ, c ≤ |(q:ℝ)*x-p| := by
  induction B with
  | zero=>exact ⟨1,zero_lt_one,by omega⟩
  | succ n ih=>
    obtain ⟨c,cp,cap⟩:=ih
    have off (p : ℤ) : ((n+1:ℕ):ℝ)*x≠p := by
      intro eq
      exact Pair.nonzero_error irr (Nat.zero_lt_succ n) p (sub_eq_zero.mpr eq)
    obtain ⟨d,dp,all_⟩:=integer_gap off
    refine ⟨min c d,lt_min cp dp,?_⟩
    intro q qp lim p
    rcases Nat.lt_or_eq_of_le lim with h|e
    · exact (min_le_left ..).trans (cap q qp (by omega) p)
    · exact e ▸ (min_le_right c d).trans (all_ p)

theorem large_denominator_of_repeats {x : ℝ} (irr : Irrational x) (xp : 0 ≤ x)
    (patch : scaledRepeats (bit x)) (B D : ℕ) :
    ∃ (p : ℤ) (q : ℕ), B < q ∧
      (q:ℝ)*((q:ℝ)^2*|x-(p:ℝ)/q|)^200 < 1/(2:ℝ)^D := by
  obtain ⟨c,cp,cap⟩:=finite_gaps irr B
  obtain ⟨K,small⟩:=pow_unbounded_of_one_lt (1/c^200) (by norm_num : (1:ℝ) < 2)
  let k:=max D K
  obtain ⟨p,q,qp,good⟩:=weighted_of_repeats xp patch k
  have mono (u : ℕ) (h : u ≤ k) : 1/(2:ℝ)^k ≤ 1/(2:ℝ)^u :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  refine ⟨p,q,?_,good.trans_le (mono D (le_max_left ..))⟩
  by_contra! near
  have gap:=cap q qp near p
  have Q : (1:ℝ) ≤ q:=by exact_mod_cast qp
  have qpos:0 < (q:ℝ):=by positivity
  have eq:(q:ℝ)*x-p=q*(x-p/q):=by field_simp
  rw [eq,abs_mul,abs_of_pos qpos] at gap
  let y:=|x-(p:ℝ)/q|
  have yn:0 ≤ y:=abs_nonneg _
  have qy:0 ≤ (q:ℝ)*y:=mul_nonneg qpos.le yn
  have gy:c ≤ (q:ℝ)^2*y:=gap.trans (by nlinarith only [mul_le_mul_of_nonneg_right Q qy])
  have floor_:c^200 ≤ (q:ℝ)*((q:ℝ)^2*y)^200:=
    (pow_le_pow_left₀ cp.le gy 200).trans (by nlinarith only [mul_le_mul_of_nonneg_right Q (show 0 ≤ ((q:ℝ)^2*y)^200 by positivity)])
  have cpos:0 < c^200:=by positivity
  have cut:1/(2:ℝ)^K < c^200:=(div_lt_iff₀ (by positivity)).mpr (by
    have v:=(div_lt_iff₀ cpos).mp small
    linarith only [v])
  exact not_lt_of_ge floor_ ((good.trans_le (mono K (le_max_right ..))).trans cut)

theorem large_denominator_approximation {x : ℝ} (irr : Irrational x) (xp : 0 ≤ x)
    (patch : longPatches (bit x)) (B D : ℕ) :
    ∃ (p : ℤ) (q : ℕ), B < q ∧
      (q:ℝ)*((q:ℝ)^2*|x-(p:ℝ)/q|)^200 < 1/(2:ℝ)^D :=
  large_denominator_of_repeats irr xp (large_ratio_repeat patch) B D

#print axioms large_denominator_approximation
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


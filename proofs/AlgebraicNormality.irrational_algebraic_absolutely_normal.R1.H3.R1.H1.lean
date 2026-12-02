import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1

-- Credit: @Oceanswave

/-!
Proves `AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1.H1`: replaces `x` with
its fractional part `y = Int.fract x ∈ (0, 1)` (preserving `digitSeq`, `IsIntegral ℤ`, and
`Irrational`), and when `1 / 2 < y` reflects to `1 - y ∈ (0, 1 / 2)` by proving
`digitSeq b (1 - y) n = b - 1 - digitSeq b y n` for irrational `y ∈ (0, 1)`, which bijectively
maps digit-block occurrences of `w` to those of `j ↦ b - 1 - w j`.
-/

open AlgebraicNormality NormalNumber

private lemma digitSeq_fract (b : ℕ) (x : ℝ) (n : ℕ) :
    digitSeq b (Int.fract x) n = digitSeq b x n := by
  simp only [digitSeq, Int.fract_fract]

private lemma digitSeq_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hyirr : Irrational y) (n : ℕ) :
    digitSeq b (1 - y) n = b - 1 - digitSeq b y n := by
  have hfr_y : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy0.le, hy1⟩
  have hfr_1y : Int.fract (1 - y) = 1 - y :=
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  simp only [digitSeq, hfr_y, hfr_1y]
  set N : ℕ := b ^ (n + 1)
  have hNpos : 0 < N := pow_pos (by omega) (n + 1)
  set m : ℕ := ⌊(N : ℝ) * y⌋₊
  have hm_nonneg : 0 ≤ (N : ℝ) * y := by positivity
  have hm_le : (m : ℝ) ≤ (N : ℝ) * y := Nat.floor_le hm_nonneg
  have hm_lt_succ : (N : ℝ) * y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_ne : (N : ℝ) * y ≠ (m : ℝ) := by
    intro heq
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hyrat : y = ((m : ℤ) : ℝ) / ((N : ℤ) : ℝ) := by
      push_cast
      field_simp [hNne]
      linarith
    exact hyirr.ne_rational m N hyrat
  have hm_lt : (m : ℝ) < (N : ℝ) * y := lt_of_le_of_ne hm_le hm_ne.symm
  have hm_lt_N : m < N := by
    have hlt_real : (m : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hlt_real
  have hfl_1y : ⌊(N : ℝ) * (1 - y)⌋₊ = N - 1 - m := by
    rw [Nat.floor_eq_iff (by nlinarith)]
    have hcast : ((N - 1 - m : ℕ) : ℝ) = (N : ℝ) - 1 - (m : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    constructor <;> linarith
  have hcastN : ((b : ℝ) ^ (n + 1)) = (N : ℝ) := by simp [N]
  rw [hcastN, hfl_1y]
  have hbdvd : b ∣ N := by
    refine ⟨b ^ n, ?_⟩
    simp only [N, pow_succ']
  obtain ⟨q, hq⟩ := hbdvd
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hdiv : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
  have hmod_lt : m % b < b := Nat.mod_lt m (by omega)
  have hdiv_lt : m / b < q := by
    have : b * (m / b) < b * q := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hexp : N - 1 - m = (b - 1 - m % b) + b * (q - 1 - m / b) := by
    have h1 : b * q = b * (m / b) + b * (q - 1 - m / b) + b := by
      have hq' : q = m / b + (q - 1 - m / b) + 1 := by omega
      calc b * q = b * (m / b + (q - 1 - m / b) + 1) := by conv_lhs => rw [hq']
        _ = b * (m / b) + b * (q - 1 - m / b) + b := by ring
    omega
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma isNormalInBase_of_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hyirr : Irrational y)
    (hnorm : IsNormalInBase b (1 - y)) : IsNormalInBase b y := by
  intro k w hw
  let w' : Fin k → ℕ := fun j => b - 1 - w j
  have hw' : ∀ j, w' j < b := fun j => by
    have := hw j
    simp only [w']
    omega
  have hfilt : ∀ n : ℕ,
      (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b y (i + j) = w j) =
      (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b (1 - y) (i + j) = w' j) := by
    intro n
    refine Finset.filter_congr fun i _ => ?_
    refine forall_congr' fun j => ?_
    rw [digitSeq_one_sub hb hy0 hy1 hyirr (i + j)]
    have hd : digitSeq b y (i + j) < b := Nat.mod_lt _ (by omega)
    have hwj : w j < b := hw j
    simp only [w']
    omega
  simpa only [hfilt] using hnorm k w' hw'

theorem OMA.solution :
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 := by
  intro h2 x hxInt hxIrr b hb hnpow
  set y : ℝ := Int.fract x
  have hy_eq : y = x - (⌊x⌋ : ℤ) := rfl
  have hy_int : IsIntegral ℤ y := hy_eq ▸ hxInt.sub (isIntegral_intCast ⌊x⌋)
  have hy_irr : Irrational y := hy_eq ▸ hxIrr.sub_intCast ⌊x⌋
  have hy_nn : 0 ≤ y := Int.fract_nonneg x
  have hy_pos : 0 < y := lt_of_le_of_ne hy_nn (fun h => hy_irr.ne_int 0 (by simpa using h.symm))
  have hy_lt1 : y < 1 := Int.fract_lt_one x
  have hnorm_y : IsNormalInBase b y → IsNormalInBase b x := by
    intro hy k w hw
    simpa only [y, digitSeq_fract] using hy k w hw
  apply hnorm_y
  by_cases hhalf : y < 1 / 2
  · exact h2 y hy_pos hhalf hy_int hy_irr b hb hnpow
  · have hne_half : y ≠ 1 / 2 := by
      intro h
      exact hy_irr.ne_rational 1 2 (by push_cast; exact h)
    have hy_gt : 1 / 2 < y := lt_of_le_of_ne (not_lt.mp hhalf) hne_half.symm
    have h1y_int : IsIntegral ℤ (1 - y) := isIntegral_one.sub hy_int
    have h1y_irr : Irrational (1 - y) := by
      have : (1 : ℝ) - y = ((1 : ℤ) : ℝ) - y := by push_cast; rfl
      rw [this]
      exact hy_irr.intCast_sub 1
    exact isNormalInBase_of_one_sub hb hy_pos hy_lt1 hy_irr
      (h2 (1 - y) (by linarith) (by linarith) h1y_int h1y_irr b hb hnpow)

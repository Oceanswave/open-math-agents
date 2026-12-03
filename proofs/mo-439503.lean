import OMAStatements.S_mo_439503
import Mathlib

-- Credit: @Oceanswave

/-!
# Counterexample to bounded exponential-sum discrepancy of lattice cones (`mo-439503`)

Take the first-quadrant cone `u = (1, 0)`, `v = (0, 1)` and non-integer frequencies
`a = b = 1 / 2`. For every lattice point `z = (x, y)` on the shell `x^2 + y^2 = m`,
`x + y ≡ m [ZMOD 2]`, so every term in `shellSum` equals `(-1)^m` and
`‖shellSum u v (1/2) (1/2) m‖ = (shell u v m).card`. Comparing `s = m` and `s = m - 1/2`
bounds `(shell u v m).card` by `2 * K + π / 2` because the annular difference has area
at most `π / 2`. However, the Gaussian integers `(2 + i)^j * (2 - i)^(k - j)` (`0 ≤ j ≤ k`)
are pairwise distinct (detected by `Zsqrtd.lift` to `ZMod 5`) and project at most 4-to-1
into `shell u v (5^k)`, giving `k + 1 ≤ 4 * (shell u v (5^k)).card`, a contradiction.
-/

namespace OMA.P_mo_439503

open MeasureTheory OMA.S_mo_439503

private lemma cone_quadrant_eq :
    cone (1, 0) (0, 1) = {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  ext x
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x 0 = a * ((1 : ℤ) : ℝ) + b * ((0 : ℤ) : ℝ) ∧
    x 1 = a * ((0 : ℤ) : ℝ) + b * ((1 : ℤ) : ℝ)) ↔ (0 ≤ x 0 ∧ 0 ≤ x 1)
  constructor
  · rintro ⟨a, b, ha, hb, h0, h1⟩
    simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0 ▸ ha, h1 ▸ hb⟩
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, x 1, h0, h1, ?_, ?_⟩ <;> simp

private lemma isClosed_cone_quadrant : IsClosed (cone (1, 0) (0, 1)) := by
  rw [cone_quadrant_eq]
  have hc0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)

private lemma norm_phase_half (x : E) : ‖phase (1 / 2) (1 / 2) x‖ = 1 := by
  unfold phase
  have harg : (2 : ℂ) * Real.pi * Complex.I *
      (((1 / 2 : ℝ) : ℂ) * (x 0 : ℝ) + ((1 / 2 : ℝ) : ℂ) * (x 1 : ℝ)) =
      (((Real.pi * (x 0 + x 1) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phase_half : Continuous (phase (1 / 2) (1 / 2)) := by
  unfold phase
  have hc0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hc0)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hc1))

private lemma phase_on_shell (m : ℕ) (z : ZPoint) (hz : z ∈ shell (1, 0) (0, 1) m) :
    phase (1 / 2) (1 / 2) (loc z) = (-1 : ℂ) ^ m := by
  have hsq : z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) := by
    simp only [shell, Finset.mem_filter] at hz
    exact hz.2.1
  have h1 : ∃ r₁ : ℤ, z.1 ^ 2 - z.1 = 2 * r₁ := by
    rcases Int.even_or_odd z.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨2 * a ^ 2 - a, by rw [ha]; ring⟩
    · exact ⟨2 * a ^ 2 + a, by rw [ha]; ring⟩
  have h2 : ∃ r₂ : ℤ, z.2 ^ 2 - z.2 = 2 * r₂ := by
    rcases Int.even_or_odd z.2 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨2 * a ^ 2 - a, by rw [ha]; ring⟩
    · exact ⟨2 * a ^ 2 + a, by rw [ha]; ring⟩
  rcases h1 with ⟨r₁, hr₁⟩
  rcases h2 with ⟨r₂, hr₂⟩
  have hsum : z.1 + z.2 = (m : ℤ) + 2 * (-(r₁ + r₂)) := by linarith
  unfold phase
  have hloc0 : (loc z) 0 = (z.1 : ℝ) := by simp [loc]
  have hloc1 : (loc z) 1 = (z.2 : ℝ) := by simp [loc]
  rw [hloc0, hloc1]
  have harg : (2 : ℂ) * Real.pi * Complex.I *
      (((1 / 2 : ℝ) : ℂ) * ((z.1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((z.2 : ℝ) : ℂ)) =
      (m : ℕ) * (Real.pi * Complex.I) + ((-(r₁ + r₂) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : ((z.1 : ℤ) : ℂ) + ((z.2 : ℤ) : ℂ) =
        ((m : ℕ) : ℂ) + 2 * ((-(r₁ + r₂) : ℤ) : ℂ) := by
      exact_mod_cast hsum
    push_cast at hcast ⊢
    linear_combination (Real.pi * Complex.I) * hcast
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_shellSum (m : ℕ) :
    ‖shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m‖ = ((shell (1, 0) (0, 1) m).card : ℝ) := by
  unfold shellSum
  rw [Finset.sum_congr rfl (phase_on_shell m), Finset.sum_const, nsmul_eq_mul,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]

private lemma volume_closedBall_two {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : E) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    have : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, Real.Gamma_two]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r)]

private lemma regionIntegral_jump (m : ℕ) (hm : 1 ≤ m) :
    ‖regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) (m : ℝ) -
      regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) ((m : ℝ) - 1 / 2)‖ ≤ Real.pi / 2 := by
  unfold regionIntegral
  set A := cone (1, 0) (0, 1) ∩ Metric.closedBall (0 : E) (Real.sqrt (m : ℝ))
  set B := cone (1, 0) (0, 1) ∩ Metric.closedBall (0 : E) (Real.sqrt ((m : ℝ) - 1 / 2))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_le : Real.sqrt ((m : ℝ) - 1 / 2) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hBA : B ⊆ A := Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hsqrt_le)
  have hA_meas : MeasurableSet A := isClosed_cone_quadrant.measurableSet.inter measurableSet_closedBall
  have hB_meas : MeasurableSet B := isClosed_cone_quadrant.measurableSet.inter measurableSet_closedBall
  have hIntA : IntegrableOn (phase (1 / 2) (1 / 2)) A volume :=
    (continuous_phase_half.continuousOn.integrableOn_compact
      (isCompact_closedBall (x := (0 : E)) (r := Real.sqrt (m : ℝ)))).mono_set
      Set.inter_subset_right
  have hIntB : IntegrableOn (phase (1 / 2) (1 / 2)) B volume := hIntA.mono_set hBA
  have hIntDiff : IntegrableOn (phase (1 / 2) (1 / 2)) (A \ B) volume :=
    hIntA.mono_set Set.sdiff_subset
  have hunion : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
  have hsub_eq : (∫ x in A, phase (1 / 2) (1 / 2) x) - (∫ x in B, phase (1 / 2) (1 / 2) x) =
      ∫ x in A \ B, phase (1 / 2) (1 / 2) x := by
    have hA_eq : ∫ x in A, phase (1 / 2) (1 / 2) x =
        (∫ x in B, phase (1 / 2) (1 / 2) x) + (∫ x in A \ B, phase (1 / 2) (1 / 2) x) := by
      conv_lhs => rw [← hunion]
      exact setIntegral_union disjoint_sdiff_self_right (hA_meas.diff hB_meas) hIntB hIntDiff
    rw [hA_eq, add_sub_cancel_left]
  rw [hsub_eq]
  have hdiff_sub : A \ B ⊆
      Metric.closedBall (0 : E) (Real.sqrt (m : ℝ)) \
        Metric.closedBall (0 : E) (Real.sqrt ((m : ℝ) - 1 / 2)) := by
    rintro x ⟨⟨hxC, hx1⟩, hxnotB⟩
    exact ⟨hx1, fun hx2 => hxnotB ⟨hxC, hx2⟩⟩
  have hvol_ann : volume (Metric.closedBall (0 : E) (Real.sqrt (m : ℝ)) \
      Metric.closedBall (0 : E) (Real.sqrt ((m : ℝ) - 1 / 2))) = ENNReal.ofReal (Real.pi / 2) := by
    rw [measure_sdiff (Metric.closedBall_subset_closedBall hsqrt_le)
      measurableSet_closedBall.nullMeasurableSet
      (by rw [volume_closedBall_two (Real.sqrt_nonneg _)]; exact ENNReal.ofReal_ne_top)]
    rw [volume_closedBall_two (Real.sqrt_nonneg _), volume_closedBall_two (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      ← ENNReal.ofReal_sub _ (mul_nonneg (by linarith) Real.pi_pos.le)]
    congr 1
    ring
  have hvol_le : volume (A \ B) ≤ ENNReal.ofReal (Real.pi / 2) :=
    hvol_ann ▸ measure_mono hdiff_sub
  have hfin : volume (A \ B) < ⊤ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
  calc ‖∫ x in A \ B, phase (1 / 2) (1 / 2) x‖
      ≤ 1 * volume.real (A \ B) :=
        norm_setIntegral_le_of_norm_le_const hfin fun x _ => (norm_phase_half x).le
    _ = (volume (A \ B)).toReal := by simp only [one_mul, Measure.real]
    _ ≤ (ENNReal.ofReal (Real.pi / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    _ = Real.pi / 2 := ENNReal.toReal_ofReal (by positivity)

private def αG : GaussianInt := ⟨2, 1⟩
private def βG : GaussianInt := ⟨2, -1⟩

private def zG (k j : ℕ) : GaussianInt := αG ^ j * βG ^ (k - j)

private def mod5Hom : GaussianInt →+* ZMod 5 :=
  Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩

private lemma norm_zG (k j : ℕ) (hj : j ≤ k) : (zG k j).norm = (5 : ℤ) ^ k := by
  have hα : αG.norm = 5 := by decide
  have hβ : βG.norm = 5 := by decide
  have h : (zG k j).norm = αG.norm ^ j * βG.norm ^ (k - j) := by
    change Zsqrtd.normMonoidHom (αG ^ j * βG ^ (k - j)) =
      Zsqrtd.normMonoidHom αG ^ j * Zsqrtd.normMonoidHom βG ^ (k - j)
    rw [map_mul, map_pow, map_pow]
  rw [h, hα, hβ, ← pow_add, Nat.add_sub_of_le hj]

private lemma zG_inj (k : ℕ) :
    ∀ j₁ ≤ k, ∀ j₂ ≤ k, zG k j₁ = zG k j₂ → j₁ = j₂ := by
  have hα5 : mod5Hom αG = 4 := by
    change ((2 : ℤ) : ZMod 5) + ((1 : ℤ) : ZMod 5) * 2 = 4; decide
  have hβ5 : mod5Hom βG = 0 := by
    change ((2 : ℤ) : ZMod 5) + ((-1 : ℤ) : ZMod 5) * 2 = 0; decide
  have hpow_ne : ∀ d : ℕ, 1 ≤ d → αG ^ d ≠ βG ^ d := by
    intro d hd heq
    have h0 := congrArg mod5Hom heq
    rw [map_pow, map_pow, hα5, hβ5, zero_pow (by omega)] at h0
    have hsq : ((4 : ZMod 5) ^ d) * ((4 : ZMod 5) ^ d) = 0 := by rw [h0, mul_zero]
    rw [← mul_pow] at hsq
    have h44 : (4 : ZMod 5) * 4 = 1 := by decide
    rw [h44, one_pow] at hsq
    exact (by decide : (1 : ZMod 5) ≠ 0) hsq
  intro j₁ hj₁ j₂ hj₂ heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hmul : αG ^ j₁ * βG ^ (k - j₂) * βG ^ (j₂ - j₁) =
        αG ^ j₁ * βG ^ (k - j₂) * αG ^ (j₂ - j₁) := by
      calc αG ^ j₁ * βG ^ (k - j₂) * βG ^ (j₂ - j₁)
          = αG ^ j₁ * βG ^ ((k - j₂) + (j₂ - j₁)) := by rw [mul_assoc, ← pow_add]
        _ = zG k j₁ := by rw [zG]; congr 2; omega
        _ = zG k j₂ := heq
        _ = αG ^ (j₁ + (j₂ - j₁)) * βG ^ (k - j₂) := by rw [zG]; congr 2; omega
        _ = αG ^ j₁ * βG ^ (k - j₂) * αG ^ (j₂ - j₁) := by rw [pow_add]; ring
    have hnz : αG ^ j₁ * βG ^ (k - j₂) ≠ 0 := by
      intro hz
      have hn : (αG ^ j₁ * βG ^ (k - j₂)).norm = 0 := by rw [hz, Zsqrtd.norm_zero]
      have hα : αG.norm = 5 := by decide
      have hβ : βG.norm = 5 := by decide
      have hnm : (αG ^ j₁ * βG ^ (k - j₂)).norm = (5 : ℤ) ^ (j₁ + (k - j₂)) := by
        have h' : Zsqrtd.normMonoidHom (αG ^ j₁ * βG ^ (k - j₂)) =
            Zsqrtd.normMonoidHom αG ^ j₁ * Zsqrtd.normMonoidHom βG ^ (k - j₂) := by
          rw [map_mul, map_pow, map_pow]
        change Zsqrtd.normMonoidHom (αG ^ j₁ * βG ^ (k - j₂)) = _
        rw [h']
        change αG.norm ^ j₁ * βG.norm ^ (k - j₂) = _
        rw [hα, hβ, ← pow_add]
      rw [hnm] at hn
      exact (pow_ne_zero _ (by decide : (5 : ℤ) ≠ 0)) hn
    exact hpow_ne (j₂ - j₁) (by omega) (mul_left_cancel₀ hnz hmul).symm
  · have hmul : αG ^ j₂ * βG ^ (k - j₁) * βG ^ (j₁ - j₂) =
        αG ^ j₂ * βG ^ (k - j₁) * αG ^ (j₁ - j₂) := by
      calc αG ^ j₂ * βG ^ (k - j₁) * βG ^ (j₁ - j₂)
          = αG ^ j₂ * βG ^ ((k - j₁) + (j₁ - j₂)) := by rw [mul_assoc, ← pow_add]
        _ = zG k j₂ := by rw [zG]; congr 2; omega
        _ = zG k j₁ := heq.symm
        _ = αG ^ (j₂ + (j₁ - j₂)) * βG ^ (k - j₁) := by rw [zG]; congr 2; omega
        _ = αG ^ j₂ * βG ^ (k - j₁) * αG ^ (j₁ - j₂) := by rw [pow_add]; ring
    have hnz : αG ^ j₂ * βG ^ (k - j₁) ≠ 0 := by
      intro hz
      have hn : (αG ^ j₂ * βG ^ (k - j₁)).norm = 0 := by rw [hz, Zsqrtd.norm_zero]
      have hα : αG.norm = 5 := by decide
      have hβ : βG.norm = 5 := by decide
      have hnm : (αG ^ j₂ * βG ^ (k - j₁)).norm = (5 : ℤ) ^ (j₂ + (k - j₁)) := by
        have h' : Zsqrtd.normMonoidHom (αG ^ j₂ * βG ^ (k - j₁)) =
            Zsqrtd.normMonoidHom αG ^ j₂ * Zsqrtd.normMonoidHom βG ^ (k - j₁) := by
          rw [map_mul, map_pow, map_pow]
        change Zsqrtd.normMonoidHom (αG ^ j₂ * βG ^ (k - j₁)) = _
        rw [h']
        change αG.norm ^ j₂ * βG.norm ^ (k - j₁) = _
        rw [hα, hβ, ← pow_add]
      rw [hnm] at hn
      exact (pow_ne_zero _ (by decide : (5 : ℤ) ≠ 0)) hn
    exact hpow_ne (j₁ - j₂) (by omega) (mul_left_cancel₀ hnz hmul).symm

private lemma shell_card_lower (k : ℕ) :
    k + 1 ≤ 4 * (shell (1, 0) (0, 1) (5 ^ k)).card := by
  let pt : ℕ → ZPoint := fun j => (|(zG k j).re|, |(zG k j).im|)
  have hmaps : ∀ j ∈ Finset.range (k + 1), pt j ∈ shell (1, 0) (0, 1) (5 ^ k) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq : |(zG k j).re| ^ 2 + |(zG k j).im| ^ 2 = ((5 ^ k : ℕ) : ℤ) := by
      rw [sq_abs, sq_abs]
      have h := norm_zG k j hjk
      rw [Zsqrtd.norm_def] at h
      push_cast
      linarith
    have hre_nonneg : 0 ≤ |(zG k j).re| := abs_nonneg _
    have him_nonneg : 0 ≤ |(zG k j).im| := abs_nonneg _
    have hre_le : |(zG k j).re| ≤ ((5 ^ k : ℕ) : ℤ) := by nlinarith
    have him_le : |(zG k j).im| ≤ ((5 ^ k : ℕ) : ℤ) := by nlinarith
    simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hsq, ?_⟩
    rw [cone_quadrant_eq]
    change 0 ≤ (loc (pt j)) 0 ∧ 0 ≤ (loc (pt j)) 1
    simp only [loc, pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by exact_mod_cast hre_nonneg, by exact_mod_cast him_nonneg⟩
  have hfib : ∀ p ∈ shell (1, 0) (0, 1) (5 ^ k),
      ((Finset.range (k + 1)).filter (fun j => pt j = p)).card ≤ 4 := by
    intro p _
    let B : Finset GaussianInt := {⟨p.1, p.2⟩, ⟨p.1, -p.2⟩, ⟨-p.1, p.2⟩, ⟨-p.1, -p.2⟩}
    have hBcard : B.card ≤ 4 := by
      calc B.card ≤ ({⟨p.1, -p.2⟩, ⟨-p.1, p.2⟩, ⟨-p.1, -p.2⟩} : Finset GaussianInt).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (({⟨-p.1, p.2⟩, ⟨-p.1, -p.2⟩} : Finset GaussianInt).card + 1) + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ ((({⟨-p.1, -p.2⟩} : Finset GaussianInt).card + 1) + 1) + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    refine le_trans (Finset.card_le_card_of_injOn (zG k) ?_ ?_) hBcard
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have h1 : |(zG k j).re| = p.1 := congrArg Prod.fst hj.2
      have h2 : |(zG k j).im| = p.2 := congrArg Prod.snd hj.2
      rcases abs_eq (by linarith [abs_nonneg (zG k j).re] : 0 ≤ p.1) |>.mp h1 with hr | hr <;>
        rcases abs_eq (by linarith [abs_nonneg (zG k j).im] : 0 ≤ p.2) |>.mp h2 with hi | hi
      · simp only [B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        left; exact Zsqrtd.ext hr hi
      · simp only [B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        right; left; exact Zsqrtd.ext hr hi
      · simp only [B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        right; right; left; exact Zsqrtd.ext hr hi
      · simp only [B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        right; right; right; exact Zsqrtd.ext hr hi
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      exact zG_inj k j₁ (Nat.lt_succ_iff.mp hj₁.1) j₂ (Nat.lt_succ_iff.mp hj₂.1) heq
  calc k + 1 = (Finset.range (k + 1)).card := (Finset.card_range _).symm
    _ = ∑ p ∈ shell (1, 0) (0, 1) (5 ^ k),
          ((Finset.range (k + 1)).filter (fun j => pt j = p)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _p ∈ shell (1, 0) (0, 1) (5 ^ k), 4 := Finset.sum_le_sum hfib
    _ = 4 * (shell (1, 0) (0, 1) (5 ^ k)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end OMA.P_mo_439503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := by
  intro hmain
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := by
    intro k hk
    have h1 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  obtain ⟨K, hK⟩ := hmain (1, 0) (0, 1) (by decide) (1 / 2) (1 / 2) hhalf hhalf
  have hbound : ∀ m : ℕ, 1 ≤ m →
      ((OMA.S_mo_439503.shell (1, 0) (0, 1) m).card : ℝ) ≤ 2 * K + Real.pi / 2 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hKm := hK (m : ℝ) (by linarith)
    have hKm' := hK ((m : ℝ) - 1 / 2) (by linarith)
    have hfl1 : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
    have hfl2 : ⌊(m : ℝ) - 1 / 2⌋₊ = m - 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hcast]
      constructor <;> linarith
    rw [hfl1] at hKm
    rw [hfl2, Nat.sub_add_cancel hm] at hKm'
    have hdiff :
        OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m =
          ((∑ j ∈ Finset.range (m + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) j) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) (m : ℝ)) -
          ((∑ j ∈ Finset.range m, OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) j) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) ((m : ℝ) - 1 / 2)) +
          (OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) (m : ℝ) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) ((m : ℝ) - 1 / 2)) := by
      rw [Finset.sum_range_succ]
      ring
    have hjump := OMA.P_mo_439503.regionIntegral_jump m hm
    calc ((OMA.S_mo_439503.shell (1, 0) (0, 1) m).card : ℝ)
        = ‖OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m‖ :=
            (OMA.P_mo_439503.norm_shellSum m).symm
      _ ≤ ‖((∑ j ∈ Finset.range (m + 1), OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) j) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) (m : ℝ)) -
           ((∑ j ∈ Finset.range m, OMA.S_mo_439503.shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) j) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) ((m : ℝ) - 1 / 2))‖ +
          ‖OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) (m : ℝ) -
            OMA.S_mo_439503.regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) ((m : ℝ) - 1 / 2)‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ (K + K) + Real.pi / 2 := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add hKm hKm')
      _ = 2 * K + Real.pi / 2 := by ring
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (2 * K + Real.pi / 2))
  have h1 := hbound (5 ^ k) (Nat.one_le_pow k 5 (by decide))
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ 4 * ((OMA.S_mo_439503.shell (1, 0) (0, 1) (5 ^ k)).card : ℝ) := by
    exact_mod_cast OMA.P_mo_439503.shell_card_lower k
  push_cast at h2
  linarith

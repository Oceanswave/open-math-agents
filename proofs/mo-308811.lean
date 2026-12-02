import OMAStatements.S_mo_308811
import Mathlib

-- Credit: @Oceanswave

/-!
# Counterexample to the shifted dyadic maximal ergodic inequality (`mo-308811`)

On `Ω = ZMod 40` with uniform probability measure `μ`, cyclic shift `T ω = ω + 1`,
shift parameter `ℓ = 2`, indicator `f = 1_{{0, 1}}`, and threshold `t = 9 / 37`,
fifteen distinct states (`{10..16} ∪ {25..29} ∪ {33..35}`) achieve shifted dyadic
average at least `1 / 4 > 9 / 37` at scales `n ∈ {1, 2, 3}` for both `e = 0` and
`e = 1`, giving LHS ≥ `15 / 40`. Meanwhile the RHS equals
`(2 / 40) * (74 / 9 - 1) = 130 / 360 < 135 / 360 = 15 / 40`, refuting both
`MET 1` and `MET 0`.
-/

namespace OMA.P_mo_308811

open MeasureTheory OMA.S_mo_308811

private def shift (ω : ZMod 40) : ZMod 40 := ω + 1

private noncomputable def μ : Measure (ZMod 40) := (40 : ENNReal)⁻¹ • Measure.count

private def g (ω : ZMod 40) : ℕ := if ω = 0 ∨ ω = 1 then 1 else 0

private def f (ω : ZMod 40) : ℝ := (g ω : ℝ)

private def hitSet : Finset (ZMod 40) :=
  {10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 33, 34, 35}

private lemma shift_iterate (i : ℕ) (ω : ZMod 40) : shift^[i] ω = ω + (i : ZMod 40) := by
  induction i with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, shift, Nat.cast_succ, add_assoc]

private lemma prob_μ : IsProbabilityMeasure μ := by
  constructor
  rw [← Finset.coe_univ]
  simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset, Finset.card_univ,
    ZMod.card, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma mp_shift : MeasurePreserving shift μ μ := by
  refine ⟨measurable_of_finite shift, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_finite shift) hs]
  simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply hs,
    Measure.count_apply (hs.preimage (measurable_of_finite shift))]
  congr 1
  have hinj : Function.Injective shift := fun _ _ h => add_right_cancel h
  rw [← hinj.encard_image, Set.image_preimage_eq s (fun y => ⟨y - 1, sub_add_cancel y 1⟩)]

private lemma hitSet_check :
    ∀ ω ∈ hitSet,
      1 ≤ ∑ i ∈ Finset.Ico (6 : ℕ) 8, g (ω + (i : ZMod 40)) ∨
      1 ≤ ∑ i ∈ Finset.Ico (12 : ℕ) 16, g (ω + (i : ZMod 40)) ∨
      2 ≤ ∑ i ∈ Finset.Ico (24 : ℕ) 32, g (ω + (i : ZMod 40)) := by
  decide

private lemma maxFun_lower (e : ℕ) (ω : ZMod 40) (n : ℕ) (hn : 1 ≤ n) (c : ℕ)
    (hc : c ≤ ∑ i ∈ Finset.Ico (3 * 2 ^ n : ℕ) (4 * 2 ^ n), g (ω + (i : ZMod 40))) :
    ENNReal.ofReal ((c : ℝ) / 2 ^ n) ≤ maxFun e 2 shift f ω := by
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le hn le_rfl))
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.Ico (3 * 2 ^ n) (4 * 2 ^ n) ⊆
      Finset.Ico ((2 * 2 - 1) * 2 ^ n) (2 * 2 * 2 ^ n + e) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hsum_eq : ∑ i ∈ Finset.Ico (3 * 2 ^ n) (4 * 2 ^ n), f (shift^[i] ω) =
      ((∑ i ∈ Finset.Ico (3 * 2 ^ n : ℕ) (4 * 2 ^ n), g (ω + (i : ZMod 40)) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shift_iterate, f]
  calc (c : ℝ)
      ≤ ((∑ i ∈ Finset.Ico (3 * 2 ^ n : ℕ) (4 * 2 ^ n), g (ω + (i : ZMod 40)) : ℕ) : ℝ) := by
          exact_mod_cast hc
    _ = ∑ i ∈ Finset.Ico (3 * 2 ^ n) (4 * 2 ^ n), f (shift^[i] ω) := hsum_eq.symm
    _ ≤ ∑ i ∈ Finset.Ico ((2 * 2 - 1) * 2 ^ n) (2 * 2 * 2 ^ n + e), f (shift^[i] ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Nat.cast_nonneg _
    _ ≤ |∑ i ∈ Finset.Ico ((2 * 2 - 1) * 2 ^ n) (2 * 2 * 2 ^ n + e), f (shift^[i] ω)| :=
        le_abs_self _

private lemma not_MET (e : ℕ) : ¬ MET e := by
  intro hMET
  have : IsProbabilityMeasure μ := prob_μ
  have h := hMET (ZMod 40) μ shift mp_shift 2 (by decide) f Integrable.of_finite
    (9 / 37 : ℝ) (by norm_num)
  have hsub : (hitSet : Set (ZMod 40)) ⊆
      {ω | ENNReal.ofReal (9 / 37 : ℝ) < maxFun e 2 shift f ω} := by
    intro ω hω
    change ENNReal.ofReal (9 / 37 : ℝ) < maxFun e 2 shift f ω
    rcases hitSet_check ω hω with h1 | h2 | h3
    · exact lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
        (maxFun_lower e ω 1 (by decide) 1 h1)
    · exact lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
        (maxFun_lower e ω 2 (by decide) 1 h2)
    · exact lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
        (maxFun_lower e ω 3 (by decide) 2 h3)
  have hcard15 : hitSet.card = 15 := by decide
  have hlhs : (40 : ENNReal)⁻¹ * 15 ≤
      μ {ω | ENNReal.ofReal (9 / 37 : ℝ) < maxFun e 2 shift f ω} := by
    calc (40 : ENNReal)⁻¹ * 15
        = μ (hitSet : Set (ZMod 40)) := by
          simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset, hcard15,
            Nat.cast_ofNat]
      _ ≤ μ {ω | ENNReal.ofReal (9 / 37 : ℝ) < maxFun e 2 shift f ω} := measure_mono hsub
  have hcard2 : ({0, 1} : Finset (ZMod 40)).card = 2 := by decide
  have hrhs_fn : Set.EqOn (fun u : ℝ => μ {ω | (9 / 37 : ℝ) * u / 2 < |f ω|})
      ((Set.Iio (74 / 9 : ℝ)).indicator (fun _ => (40 : ENNReal)⁻¹ * 2)) (Set.Ioi (1 : ℝ)) := by
    intro u hu
    dsimp only
    have hu1 : (1 : ℝ) < u := hu
    by_cases hlt : u < 74 / 9
    · rw [Set.indicator_of_mem (show u ∈ Set.Iio (74 / 9 : ℝ) from hlt)]
      have hset : {ω : ZMod 40 | (9 / 37 : ℝ) * u / 2 < |f ω|} =
          (({0, 1} : Finset (ZMod 40)) : Set (ZMod 40)) := by
        ext ω
        change (9 / 37 : ℝ) * u / 2 < |f ω| ↔ ω ∈ (({0, 1} : Finset (ZMod 40)) : Set (ZMod 40))
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, f, g]
        split_ifs with hω
        · simp only [Nat.cast_one, abs_one]
          exact ⟨fun _ => hω, fun _ => by linarith⟩
        · simp only [Nat.cast_zero, abs_zero]
          exact ⟨fun hlt' => by linarith, fun hor => absurd hor hω⟩
      rw [hset]
      simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset, hcard2,
        Nat.cast_ofNat]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Iio (74 / 9 : ℝ) from hlt)]
      have hset : {ω : ZMod 40 | (9 / 37 : ℝ) * u / 2 < |f ω|} = ∅ := by
        ext ω
        change (9 / 37 : ℝ) * u / 2 < |f ω| ↔ False
        simp only [iff_false, f, g]
        split_ifs
        · simp only [Nat.cast_one, abs_one]; linarith
        · simp only [Nat.cast_zero, abs_zero]; linarith
      rw [hset, measure_empty]
  have hrhs : ∫⁻ u in Set.Ioi (1 : ℝ), μ {ω | (9 / 37 : ℝ) * u / 2 < |f ω|} =
      (40 : ENNReal)⁻¹ * 2 * ENNReal.ofReal (74 / 9 - 1) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hrhs_fn,
      setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
      setLIntegral_const, Real.volume_Ioo]
  have hineq : (40 : ENNReal)⁻¹ * 15 ≤ (40 : ENNReal)⁻¹ * 2 * ENNReal.ofReal (74 / 9 - 1) :=
    hrhs ▸ le_trans hlhs h
  have hL : (40 : ENNReal)⁻¹ * 15 = ENNReal.ofReal (15 / 40) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
  have hR : (40 : ENNReal)⁻¹ * 2 * ENNReal.ofReal (74 / 9 - 1) = ENNReal.ofReal (130 / 360) := by
    have heq : (130 / 360 : ℝ) = 40⁻¹ * 2 * (74 / 9 - 1) := by norm_num
    rw [heq, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
  rw [hL, hR, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hineq
  norm_num at hineq

end OMA.P_mo_308811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h1 | h0)
  · exact OMA.P_mo_308811.not_MET 1 h1
  · exact OMA.P_mo_308811.not_MET 0 h0

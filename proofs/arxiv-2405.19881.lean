import OMAStatements.S_arxiv_2405_19881
import Mathlib

-- Credit: @Oceanswave
-- Genuine counterexample in dimension d = 1: a stationary mixture over k : ℕ (with weights 2^{-(k+1)})
-- of uniformly phase-shifted periodic block displacements of period 2 * L_k (L_k = 4 * 4^k), shifting
-- the first half of each period by +L_k onto the second half. Each realization has bounded shifts
-- (so count < ∞ everywhere), yet at radii r_k = 4^k the variance satisfies
-- evariance (count r_k) / r_k ≥ 2^{k - 2} → ∞, refuting Hyperuniformity.

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OMA.P_arxiv_2405_19881

open OMA.S_arxiv_2405_19881

private def L (k : ℕ) : ℕ := 4 * 4 ^ k

private lemma L_pos (k : ℕ) : 0 < L k := by
  unfold L
  positivity

private abbrev Ω : Type := Σ k : ℕ, Fin (2 * L k)

private local instance : MeasurableSpace Ω := ⊤

private noncomputable def A1 : (Fin 1 → ℝ) ≃ₗ[ℝ] Point 1 :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm

private lemma norm_point1 (x : Point 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma A1_apply (v : Fin 1 → ℝ) : (A1 v) 0 = v 0 := rfl

private noncomputable def w (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (ω.1 + 1) / (2 * (L ω.1 : ℝ)))

private noncomputable def μ : Measure Ω :=
  Measure.sum fun ω : Ω => w ω • Measure.dirac ω

private lemma μ_univ : μ Set.univ = 1 := by
  rw [μ, Measure.sum_apply_of_countable]
  have h1 : ∀ ω : Ω, (w ω • Measure.dirac ω) Set.univ = w ω := by
    intro ω
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ ω), mul_one]
  simp_rw [h1]
  rw [ENNReal.tsum_sigma']
  have hrow : ∀ k : ℕ, (∑' φ : Fin (2 * L k), w ⟨k, φ⟩) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    intro k
    rw [tsum_fintype]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast (2 * L k)]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hLne : (2 * (L k : ℝ)) ≠ 0 := by
      have := L_pos k
      positivity
    have hmul : ((2 * L k : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (2 * (L k : ℝ))) =
        (2 : ℝ)⁻¹ ^ (k + 1) := by
      push_cast
      exact mul_div_cancel₀ _ hLne
    rw [hmul, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  simp_rw [hrow]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma isProb_μ : IsProbabilityMeasure μ := ⟨μ_univ⟩

private def shiftPhase (a : ℤ) (k : ℕ) (φ : Fin (2 * L k)) : Fin (2 * L k) :=
  ⟨(((φ.val : ℤ) + a) % (2 * (L k : ℤ))).toNat, by
    have hL : (0 : ℤ) < 2 * (L k : ℤ) := by
      have := L_pos k
      omega
    have hnn : 0 ≤ ((φ.val : ℤ) + a) % (2 * (L k : ℤ)) := Int.emod_nonneg _ (ne_of_gt hL)
    have hlt : ((φ.val : ℤ) + a) % (2 * (L k : ℤ)) < 2 * (L k : ℤ) := Int.emod_lt_of_pos _ hL
    omega⟩

private lemma shiftPhase_inv (a : ℤ) (k : ℕ) (φ : Fin (2 * L k)) :
    shiftPhase (-a) k (shiftPhase a k φ) = φ := by
  apply Fin.ext
  simp only [shiftPhase]
  have hL : (0 : ℤ) < 2 * (L k : ℤ) := by
    have := L_pos k
    omega
  have hnn : 0 ≤ ((φ.val : ℤ) + a) % (2 * (L k : ℤ)) := Int.emod_nonneg _ (ne_of_gt hL)
  have h1 : (((((φ.val : ℤ) + a) % (2 * (L k : ℤ))).toNat : ℤ) + -a) % (2 * (L k : ℤ)) =
      (φ.val : ℤ) := by
    rw [Int.toNat_of_nonneg hnn, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have heq : (φ.val : ℤ) + a + -a = (φ.val : ℤ) := by ring
    rw [heq]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := φ.isLt; omega)
  rw [h1]
  exact Int.toNat_natCast φ.val

private def shiftEquiv (a : ℤ) : Ω ≃ Ω where
  toFun ω := ⟨ω.1, shiftPhase a ω.1 ω.2⟩
  invFun ω := ⟨ω.1, shiftPhase (-a) ω.1 ω.2⟩
  left_inv ω := by
    cases ω with
    | mk k φ =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact shiftPhase_inv a k φ
  right_inv ω := by
    cases ω with
    | mk k φ =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      simpa only [neg_neg] using shiftPhase_inv (-a) k φ

private lemma map_shiftEquiv (a : ℤ) : Measure.map (shiftEquiv a) μ = μ := by
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs]
  rw [μ, Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  rw [← (shiftEquiv a).tsum_eq (fun ω => (w ω • Measure.dirac ω) s)]
  congr 1
  funext ω
  have hw : w (shiftEquiv a ω) = w ω := rfl
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, hw]
  by_cases hmem : shiftEquiv a ω ∈ s
  · have hpre : ω ∈ shiftEquiv a ⁻¹' s := hmem
    rw [Measure.dirac_apply_of_mem hpre, Measure.dirac_apply_of_mem hmem]
  · have hpre : ω ∉ shiftEquiv a ⁻¹' s := hmem
    rw [Measure.dirac_apply, Measure.dirac_apply, Set.indicator_of_notMem hpre,
      Set.indicator_of_notMem hmem]

private def shiftVal (z : ℤ) (ω : Ω) : ℤ :=
  if (z + (ω.2.val : ℤ)) % (2 * (L ω.1 : ℤ)) < (L ω.1 : ℤ) then (L ω.1 : ℤ) else 0

private lemma shiftVal_add (z a : ℤ) (ω : Ω) :
    shiftVal (z + a) ω = shiftVal z (shiftEquiv a ω) := by
  simp only [shiftVal, shiftEquiv, Equiv.coe_fn_mk, shiftPhase]
  have hL : (0 : ℤ) < 2 * (L ω.1 : ℤ) := by
    have := L_pos ω.1
    omega
  have hnn : 0 ≤ ((ω.2.val : ℤ) + a) % (2 * (L ω.1 : ℤ)) := Int.emod_nonneg _ (ne_of_gt hL)
  have hmod : (z + a + (ω.2.val : ℤ)) % (2 * (L ω.1 : ℤ)) =
      (z + ((((ω.2.val : ℤ) + a) % (2 * (L ω.1 : ℤ))).toNat : ℤ)) % (2 * (L ω.1 : ℤ)) := by
    rw [Int.toNat_of_nonneg hnn]
    conv_rhs => rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1
    ring
  rw [hmod]
  rfl

private noncomputable def p (z : Site 1) (ω : Ω) : Point 1 :=
  A1 fun _ => (shiftVal (z 0) ω : ℝ)

private lemma p_stationary (a : Site 1) :
    Measure.map (fun ω z => p (z + a) ω) μ = Measure.map (fun ω z => p z ω) μ := by
  have hcomp : (fun ω z => p (z + a) ω) = (fun ω z => p z ω) ∘ shiftEquiv (a 0) := by
    funext ω z
    simp only [Function.comp_apply, p, Pi.add_apply, shiftVal_add]
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, map_shiftEquiv]

private lemma count_eval_norm (z : Site 1) (ω : Ω) (u : Fin 1 → ℝ) :
    ‖A1 (fun i => (z i : ℝ) + u i) + p z ω‖ = |(z 0 : ℝ) + u 0 + (shiftVal (z 0) ω : ℝ)| := by
  rw [norm_point1, PiLp.add_apply, A1_apply, p, A1_apply]

private lemma count_lt_top (r : ℝ) (ω : Ω × (Fin 1 → ℝ)) : count A1 p r ω < ∞ := by
  let M : ℤ := ⌈|r| + |ω.2 0| + (L ω.1.1 : ℝ)⌉
  let S : Finset (Site 1) := (Finset.Icc (-M) M).image (fun m (_ : Fin 1) => m)
  have hzero : ∀ z : Site 1, z ∉ S →
      (if ‖A1 (fun i => (z i : ℝ) + ω.2 i) + p z ω.1‖ ≤ r then (1 : ℝ≥0∞) else 0) = 0 := by
    intro z hz
    rw [if_neg]
    intro hle
    rw [count_eval_norm] at hle
    have hsh_ge : (0 : ℝ) ≤ (shiftVal (z 0) ω.1 : ℝ) := by
      unfold shiftVal
      split_ifs <;> simp
    have hsh_le : (shiftVal (z 0) ω.1 : ℝ) ≤ (L ω.1.1 : ℝ) := by
      unfold shiftVal
      split_ifs <;> simp
    have habs : |(z 0 : ℝ)| ≤ |r| + |ω.2 0| + (L ω.1.1 : ℝ) := by
      have h1 := abs_le.mp hle
      have h2 := le_abs_self r
      have h3 := neg_abs_le (ω.2 0)
      have h4 := le_abs_self (ω.2 0)
      rw [abs_le]
      constructor <;> linarith
    have hM : |r| + |ω.2 0| + (L ω.1.1 : ℝ) ≤ (M : ℝ) := Int.le_ceil _
    have hbounds : (-M : ℤ) ≤ z 0 ∧ z 0 ≤ M := by
      have habs' : |(z 0 : ℝ)| ≤ (M : ℝ) := habs.trans hM
      rw [abs_le] at habs'
      exact ⟨by exact_mod_cast habs'.1, by exact_mod_cast habs'.2⟩
    apply hz
    refine Finset.mem_image.mpr ⟨z 0, Finset.mem_Icc.mpr hbounds, ?_⟩
    funext i
    rw [Fin.eq_zero i]
  rw [count, tsum_eq_sum hzero]
  calc
    ∑ z ∈ S, (if ‖A1 (fun i => (z i : ℝ) + ω.2 i) + p z ω.1‖ ≤ r then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _z ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = (S.card : ℝ≥0∞) := by simp
    _ < ∞ := ENNReal.natCast_lt_top S.card

private lemma uniformShift_cube : uniformShift 1 (cube 1) = 1 := by
  rw [uniformShift, Measure.restrict_apply_self, cube, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_one, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

private def emb0 (k : ℕ) : Fin (4 ^ k) ↪ Ω where
  toFun j := ⟨k, ⟨4 ^ k + 1 + j.val, by unfold L; have := j.isLt; omega⟩⟩
  inj' j1 j2 h := by
    have h1 : (⟨4 ^ k + 1 + j1.val, _⟩ : Fin (2 * L k)) = ⟨4 ^ k + 1 + j2.val, _⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h2 : 4 ^ k + 1 + j1.val = 4 ^ k + 1 + j2.val := congrArg Fin.val h1
    exact Fin.ext (by omega)

private def emb1 (k : ℕ) : Fin (4 ^ k) ↪ Ω where
  toFun j := ⟨k, ⟨5 * 4 ^ k + 1 + j.val, by unfold L; have := j.isLt; omega⟩⟩
  inj' j1 j2 h := by
    have h1 : (⟨5 * 4 ^ k + 1 + j1.val, _⟩ : Fin (2 * L k)) = ⟨5 * 4 ^ k + 1 + j2.val, _⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h2 : 5 * 4 ^ k + 1 + j1.val = 5 * 4 ^ k + 1 + j2.val := congrArg Fin.val h1
    exact Fin.ext (by omega)

private lemma μ_range_emb_ge (k : ℕ) (e : Fin (4 ^ k) ↪ Ω) (hfst : ∀ j, (e j).1 = k) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / 8) ≤ μ (Set.range e) := by
  rw [μ, Measure.sum_apply_of_countable]
  have hle := ENNReal.sum_le_tsum (f := fun ω : Ω => (w ω • Measure.dirac ω) (Set.range e))
    (Finset.univ.map e)
  refine le_trans ?_ hle
  rw [Finset.sum_map]
  have hterm : ∀ j : Fin (4 ^ k),
      (w (e j) • Measure.dirac (e j)) (Set.range e) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / (2 * (L k : ℝ))) := by
    intro j
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_range_self j), mul_one]
    simp only [w, hfst j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast (4 ^ k), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hLeq : (2 * (L k : ℝ)) = 8 * (4 ^ k : ℝ) := by
    unfold L
    push_cast
    ring
  rw [hLeq]
  push_cast
  have hcalc : (4 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (k + 1) / (8 * (4 : ℝ) ^ k)) =
      (2 : ℝ)⁻¹ ^ (k + 1) / 8 := by
    rw [← mul_div_assoc, div_eq_iff (by positivity : (8 : ℝ) * (4 : ℝ) ^ k ≠ 0)]
    ring
  exact hcalc.ge

private lemma count_eq_zero_on_emb0 (k : ℕ) (j : Fin (4 ^ k)) (u : Fin 1 → ℝ) (hu : u ∈ cube 1) :
    count A1 p (4 ^ k : ℝ) (emb0 k j, u) = 0 := by
  have hu0 : 0 ≤ u 0 ∧ u 0 < 1 := hu 0 (Set.mem_univ 0)
  rw [count, tsum_eq_sum (s := ∅)]
  · simp
  · intro z _
    rw [if_neg]
    intro hle
    rw [count_eval_norm] at hle
    set R : ℤ := ((4 ^ k : ℕ) : ℤ) with hRdef
    have hRpos : 0 < R := by rw [hRdef]; positivity
    have hL : (L k : ℤ) = 4 * R := by unfold L; rw [hRdef]; push_cast; ring
    set φ : ℤ := ((emb0 k j).2.val : ℤ)
    have hφeq : φ = ((4 ^ k + 1 + j.val : ℕ) : ℤ) := rfl
    have hφ : R + 1 ≤ φ ∧ φ ≤ 2 * R := by
      have hj := j.isLt
      rw [hφeq, hRdef]
      omega
    set m : ℤ := z 0
    set q : ℤ := (m + φ) / (8 * R)
    set rem : ℤ := (m + φ) % (8 * R)
    have hdiv : rem + 8 * R * q = m + φ := Int.emod_add_mul_ediv (m + φ) (8 * R)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
    have hrem_lt : rem < 8 * R := Int.emod_lt_of_pos _ (by omega)
    have hsh : shiftVal m (emb0 k j) = if rem < 4 * R then 4 * R else 0 := by
      change (if (m + φ) % (2 * (L k : ℤ)) < (L k : ℤ) then (L k : ℤ) else 0) = _
      rw [hL, show (2 * (4 * R) : ℤ) = 8 * R by ring]
    have hms : (2 * R ≤ m + shiftVal m (emb0 k j) - 8 * R * q) ∧
        (m + shiftVal m (emb0 k j) - 8 * R * q ≤ 7 * R - 1) := by
      rw [hsh]
      split_ifs with hlt <;> omega
    have hcases : m + shiftVal m (emb0 k j) ≤ -R - 1 ∨ 2 * R ≤ m + shiftVal m (emb0 k j) := by
      by_cases hq : 0 ≤ q
      · right; nlinarith
      · left; nlinarith
    have hle' := abs_le.mp hle
    have hRreal : (4 ^ k : ℝ) = (R : ℝ) := by rw [hRdef]; push_cast; rfl
    rw [hRreal] at hle'
    rcases hcases with hneg | hpos
    · have hnegR : (m : ℝ) + (shiftVal m (emb0 k j) : ℝ) ≤ -(R : ℝ) - 1 := by exact_mod_cast hneg
      linarith
    · have hposR : 2 * (R : ℝ) ≤ (m : ℝ) + (shiftVal m (emb0 k j) : ℝ) := by exact_mod_cast hpos
      have hRrealPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
      linarith

private def siteEmb (k : ℕ) : Fin (4 * 4 ^ k) ↪ Site 1 where
  toFun j := fun _ =>
    if j.val < 2 * 4 ^ k then (j.val : ℤ) - (4 ^ k : ℤ)
    else (j.val : ℤ) - 7 * (4 ^ k : ℤ)
  inj' j1 j2 h := by
    have h0 := congrFun h 0
    have hj1 := j1.isLt
    have hj2 := j2.isLt
    have h4 : (0 : ℕ) < 4 ^ k := by positivity
    apply Fin.ext
    dsimp only at h0
    set P : ℕ := 4 ^ k
    have hPZ : ((4 : ℤ) ^ k) = (P : ℤ) := by push_cast [P]; rfl
    rw [hPZ] at h0
    split_ifs at h0 <;> omega

private lemma count_ge_on_emb1 (k : ℕ) (j : Fin (4 ^ k)) (u : Fin 1 → ℝ) (hu : u ∈ cube 1) :
    ((4 * 4 ^ k : ℕ) : ℝ≥0∞) ≤ count A1 p (4 ^ k : ℝ) (emb1 k j, u) := by
  have hu0 : 0 ≤ u 0 ∧ u 0 < 1 := hu 0 (Set.mem_univ 0)
  rw [count]
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.map (siteEmb k)))
  rw [Finset.sum_map]
  have hterm : ∀ t : Fin (4 * 4 ^ k),
      (if ‖A1 (fun i => (siteEmb k t i : ℝ) + u i) + p (siteEmb k t) (emb1 k j)‖ ≤ (4 ^ k : ℝ)
        then (1 : ℝ≥0∞) else 0) = 1 := by
    intro t
    rw [if_pos]
    rw [count_eval_norm]
    set R : ℤ := ((4 ^ k : ℕ) : ℤ) with hRdef
    have hL : (L k : ℤ) = 4 * R := by unfold L; rw [hRdef]; push_cast; ring
    set φ : ℤ := ((emb1 k j).2.val : ℤ)
    have hφeq : φ = ((5 * 4 ^ k + 1 + j.val : ℕ) : ℤ) := rfl
    have hφ : 5 * R + 1 ≤ φ ∧ φ ≤ 6 * R := by
      have hj := j.isLt
      rw [hφeq, hRdef]
      omega
    have hRreal : (4 ^ k : ℝ) = (R : ℝ) := by rw [hRdef]; push_cast; rfl
    rw [hRreal, abs_le]
    have ht := t.isLt
    by_cases hlt : t.val < 2 * 4 ^ k
    · have hm : siteEmb k t 0 = (t.val : ℤ) - R := by
        change (if t.val < 2 * 4 ^ k then (t.val : ℤ) - (4 ^ k : ℤ)
          else (t.val : ℤ) - 7 * (4 ^ k : ℤ)) = (t.val : ℤ) - R
        rw [if_pos hlt, hRdef]
        push_cast; rfl
      have hsum_range : 4 * R ≤ siteEmb k t 0 + φ ∧ siteEmb k t 0 + φ < 8 * R := by omega
      have hsh : shiftVal (siteEmb k t 0) (emb1 k j) = 0 := by
        change (if (siteEmb k t 0 + φ) % (2 * (L k : ℤ)) < (L k : ℤ) then (L k : ℤ) else 0) = 0
        rw [hL, show (2 * (4 * R) : ℤ) = 8 * R by ring]
        rw [Int.emod_eq_of_lt (by omega) hsum_range.2]
        rw [if_neg (by omega)]
      rw [hsh]
      have hm_bounds : -R ≤ siteEmb k t 0 ∧ siteEmb k t 0 ≤ R - 1 := by omega
      have h1 : -(R : ℝ) ≤ (siteEmb k t 0 : ℝ) := by exact_mod_cast hm_bounds.1
      have h2 : (siteEmb k t 0 : ℝ) ≤ (R : ℝ) - 1 := by exact_mod_cast hm_bounds.2
      simp only [Int.cast_zero, add_zero]
      constructor <;> linarith
    · have hm : siteEmb k t 0 = (t.val : ℤ) - 7 * R := by
        change (if t.val < 2 * 4 ^ k then (t.val : ℤ) - (4 ^ k : ℤ)
          else (t.val : ℤ) - 7 * (4 ^ k : ℤ)) = (t.val : ℤ) - 7 * R
        rw [if_neg hlt, hRdef]
        push_cast; rfl
      have hsum_range : 0 ≤ siteEmb k t 0 + φ ∧ siteEmb k t 0 + φ < 4 * R := by omega
      have hsh : shiftVal (siteEmb k t 0) (emb1 k j) = 4 * R := by
        change (if (siteEmb k t 0 + φ) % (2 * (L k : ℤ)) < (L k : ℤ) then (L k : ℤ) else 0) = 4 * R
        rw [hL, show (2 * (4 * R) : ℤ) = 8 * R by ring]
        rw [Int.emod_eq_of_lt hsum_range.1 (by omega)]
        rw [if_pos hsum_range.2]
      rw [hsh]
      have hm_bounds : -R ≤ siteEmb k t 0 + 4 * R ∧ siteEmb k t 0 + 4 * R ≤ R - 1 := by omega
      have h1 : -(R : ℝ) ≤ (siteEmb k t 0 : ℝ) + ((4 * R : ℤ) : ℝ) := by exact_mod_cast hm_bounds.1
      have h2 : (siteEmb k t 0 : ℝ) + ((4 * R : ℤ) : ℝ) ≤ (R : ℝ) - 1 := by exact_mod_cast hm_bounds.2
      constructor <;> linarith
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact le_rfl

private lemma sFinite_uniformShift1 : SFinite (uniformShift 1) := by
  unfold uniformShift
  infer_instance

private lemma evariance_ratio_ge_two (k : ℕ) (hk : 3 ≤ k) :
    (2 : ℝ≥0∞) ≤
      evariance (fun ω => (count A1 p (4 ^ k : ℝ) ω).toReal) (μ.prod (uniformShift 1)) /
        ENNReal.ofReal (4 ^ k : ℝ) ^ 1 := by
  have : SFinite (uniformShift 1) := sFinite_uniformShift1
  let ν : Measure (Ω × (Fin 1 → ℝ)) := μ.prod (uniformShift 1)
  let X : Ω × (Fin 1 → ℝ) → ℝ := fun ω => (count A1 p (4 ^ k : ℝ) ω).toReal
  let m : ℝ := ν[X]
  let r : ℝ := (4 ^ k : ℝ)
  have hrpos : 0 < r := by positivity
  have hcube_meas : MeasurableSet (cube 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hEv : ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / 8) ≤
      evariance X ν := by
    rw [evariance_eq_lintegral_ofReal]
    by_cases hm : 2 * r ≤ m
    · let E : Set (Ω × (Fin 1 → ℝ)) := Set.range (emb0 k) ×ˢ cube 1
      have hEm : MeasurableSet E := MeasurableSet.prod MeasurableSet.of_discrete hcube_meas
      have hmeas : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / 8) ≤ ν E := by
        rw [show ν E = μ (Set.range (emb0 k)) * uniformShift 1 (cube 1) from
          Measure.prod_prod _ _]
        rw [uniformShift_cube, mul_one]
        exact μ_range_emb_ge k (emb0 k) (fun _ => rfl)
      calc
        ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / 8)
          ≤ ENNReal.ofReal (4 * r ^ 2) * ν E := mul_le_mul' le_rfl hmeas
        _ = ∫⁻ _ in E, ENNReal.ofReal (4 * r ^ 2) ∂ν := (setLIntegral_const E _).symm
        _ ≤ ∫⁻ ω in E, ENNReal.ofReal ((X ω - m) ^ 2) ∂ν := by
            refine setLIntegral_mono' hEm fun ω hω => ?_
            rcases ω with ⟨ω1, u⟩
            rcases hω with ⟨⟨j, rfl⟩, hu⟩
            have hX0 : X (emb0 k j, u) = 0 := by
              simp only [X, count_eq_zero_on_emb0 k j u hu, ENNReal.toReal_zero]
            rw [hX0]
            apply ENNReal.ofReal_le_ofReal
            nlinarith
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((X ω - m) ^ 2) ∂ν := setLIntegral_le_lintegral E _
    · push Not at hm
      let E : Set (Ω × (Fin 1 → ℝ)) := Set.range (emb1 k) ×ˢ cube 1
      have hEm : MeasurableSet E := MeasurableSet.prod MeasurableSet.of_discrete hcube_meas
      have hmeas : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / 8) ≤ ν E := by
        rw [show ν E = μ (Set.range (emb1 k)) * uniformShift 1 (cube 1) from
          Measure.prod_prod _ _]
        rw [uniformShift_cube, mul_one]
        exact μ_range_emb_ge k (emb1 k) (fun _ => rfl)
      calc
        ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / 8)
          ≤ ENNReal.ofReal (4 * r ^ 2) * ν E := mul_le_mul' le_rfl hmeas
        _ = ∫⁻ _ in E, ENNReal.ofReal (4 * r ^ 2) ∂ν := (setLIntegral_const E _).symm
        _ ≤ ∫⁻ ω in E, ENNReal.ofReal ((X ω - m) ^ 2) ∂ν := by
            refine setLIntegral_mono' hEm fun ω hω => ?_
            rcases ω with ⟨ω1, u⟩
            rcases hω with ⟨⟨j, rfl⟩, hu⟩
            have hXge : 4 * r ≤ X (emb1 k j, u) := by
              have h1 := count_ge_on_emb1 k j u hu
              have hfin : count A1 p r (emb1 k j, u) ≠ ∞ :=
                ne_of_lt (count_lt_top r (emb1 k j, u))
              have h2 := ENNReal.toReal_mono hfin h1
              rw [ENNReal.toReal_natCast] at h2
              simpa only [X, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2
            apply ENNReal.ofReal_le_ofReal
            nlinarith
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((X ω - m) ^ 2) ∂ν := setLIntegral_le_lintegral E _
  have hdiv := ENNReal.div_le_div_right hEv (ENNReal.ofReal r ^ 1)
  refine le_trans ?_ hdiv
  rw [pow_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hrpos]
  rw [← ENNReal.ofReal_ofNat 2]
  apply ENNReal.ofReal_le_ofReal
  have hpow2 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : 8 ≤ 2 ^ k := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast hnat
  have h4eq : r = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    simp only [r]
    rw [← mul_pow]
    norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [h4eq]
  have hsimp : 4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ^ 2 * ((2 : ℝ)⁻¹ ^ (k + 1) / 8) /
      ((2 : ℝ) ^ k * (2 : ℝ) ^ k) = (2 : ℝ) ^ k / 4 := by
    have hne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2pos
    rw [pow_succ, inv_pow]
    have h1 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ hne
    have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ k ≠ 0 := mul_ne_zero hne hne
    rw [div_eq_iff h2]
    linear_combination (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) / 4 * h1
  rw [hsimp]
  linarith

end OMA.P_arxiv_2405_19881

open OMA.P_arxiv_2405_19881 OMA.S_arxiv_2405_19881 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) := by
  intro h
  let : MeasurableSpace Ω := ⊤
  have : IsProbabilityMeasure μ := isProb_μ
  have htend := h 1 Nat.one_pos A1 Ω μ p
    (fun _ => Measurable.of_discrete)
    p_stationary
    (fun r => Filter.Eventually.of_forall (count_lt_top r))
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (max N 3)
  have hk3 : 3 ≤ k := by
    have hlt : (3 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right N 3) hk
    exact_mod_cast hlt.le
  have hNle : N ≤ (4 ^ k : ℝ) := by
    have hkN : N < (k : ℝ) := lt_of_le_of_lt (le_max_left N 3) hk
    have hk4 : (k : ℝ) ≤ (4 ^ k : ℝ) := by
      have hnat : k ≤ 4 ^ k := le_trans (Nat.lt_two_pow_self.le)
        (Nat.pow_le_pow_left (by norm_num) k)
      exact_mod_cast hnat
    linarith
  have hle1 := hN (4 ^ k : ℝ) hNle
  have hge2 := evariance_ratio_ge_two k hk3
  have h2le1 : (2 : ℝ≥0∞) ≤ 1 := hge2.trans hle1
  norm_num at h2le1

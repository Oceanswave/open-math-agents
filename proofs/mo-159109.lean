import OMAStatements.S_mo_159109
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-159109`.

In `ℝ²` (`State 2 = Fin 2 → ℝ`), define the globally continuous vector field
- `f(x, y) = ((1 - y) x, -y)` for `y ≤ 1`,
- `f(x, y) = (-2 (y - 1) sgn(x) √|x|, -y)` for `y > 1`.

Its explicit forward semiflow `flow` is globally continuous on `ℝ² × [0, ∞)`, satisfies
`flow z 0 = z`, the semigroup property, and `HasDerivWithinAt (flow z) (f (flow z t)) (Ici 0) t`.
The smooth Lyapunov function `V(x, y) = 2 y² - x² / (1 + x²)` satisfies `dV(f z) < 0`
whenever `f z ≠ 0`. The origin `0` is an unstable equilibrium (with `f` smooth near `0` and
linearization `diag(1, -1)`). However, every point in the open rectangle `(-1, 1) × (4, 5)`
(of Lebesgue measure `2 > 0`) hits `x = 0` in finite time before `y` reaches `1` and then
converges to `0` along the `y`-axis, so `0` is in its omega-limit set.
-/

namespace OMA.S_mo_159109_Proof

noncomputable section

open MeasureTheory Set Filter Topology

private abbrev S2 := OMA.S_mo_159109.State 2

private def sroot (x : ℝ) : ℝ :=
  Real.sqrt x - Real.sqrt (-x)

private def vecField (z : S2) : S2 :=
  ![if z 1 ≤ 1 then (1 - z 1) * z 0 else -2 * (z 1 - 1) * sroot (z 0), -z 1]

private def crossTime (y : ℝ) : ℝ :=
  Real.log (max y 1)

private def posSq (u : ℝ) : ℝ :=
  (max u 0) ^ 2

private def shrink (x a : ℝ) : ℝ :=
  posSq (Real.sqrt x - a) - posSq (Real.sqrt (-x) - a)

private def flow (z : S2) (t : ℝ) : S2 :=
  let t₁ := min t (crossTime (z 1))
  let t₂ := t - t₁
  let y₁ := z 1 * Real.exp (-t₁)
  let a := z 1 * (1 - Real.exp (-t₁)) - t₁
  ![shrink (z 0) a * Real.exp (t₂ - y₁ * (1 - Real.exp (-t₂))), z 1 * Real.exp (-t)]

private lemma posSq_of_nonpos {u : ℝ} (hu : u ≤ 0) : posSq u = 0 := by
  unfold posSq
  rw [max_eq_right hu]
  ring

private lemma posSq_nonneg (u : ℝ) : 0 ≤ posSq u := by
  unfold posSq
  positivity

private lemma sroot_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sroot x = Real.sqrt x := by
  unfold sroot
  rw [Real.sqrt_eq_zero_of_nonpos (show -x ≤ 0 by linarith), sub_zero]

private lemma sroot_of_nonpos {x : ℝ} (hx : x ≤ 0) : sroot x = -Real.sqrt (-x) := by
  unfold sroot
  rw [Real.sqrt_eq_zero_of_nonpos hx, zero_sub]

private lemma shrink_zero (x : ℝ) : shrink x 0 = x := by
  unfold shrink posSq
  rcases le_total 0 x with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos (show -x ≤ 0 by linarith), sub_zero, sub_zero, max_self,
      max_eq_left (Real.sqrt_nonneg x), Real.sq_sqrt hx]
    ring
  · rw [Real.sqrt_eq_zero_of_nonpos hx, sub_zero, sub_zero, max_self,
      max_eq_left (Real.sqrt_nonneg (-x)), Real.sq_sqrt (by linarith)]
    ring

private lemma shrink_of_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    shrink x a = posSq (Real.sqrt x - a) := by
  unfold shrink
  rw [Real.sqrt_eq_zero_of_nonpos (show -x ≤ 0 by linarith),
    posSq_of_nonpos (show 0 - a ≤ 0 by linarith), sub_zero]

private lemma shrink_of_nonpos {x a : ℝ} (hx : x ≤ 0) (ha : 0 ≤ a) :
    shrink x a = -posSq (Real.sqrt (-x) - a) := by
  unfold shrink
  rw [Real.sqrt_eq_zero_of_nonpos hx, posSq_of_nonpos (by linarith), zero_sub]

private lemma sroot_shrink {x a : ℝ} (ha : 0 ≤ a) :
    sroot (shrink x a) = max (Real.sqrt x - a) 0 - max (Real.sqrt (-x) - a) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [shrink_of_nonneg hx ha, sroot_of_nonneg (posSq_nonneg _), posSq,
      Real.sqrt_sq (le_max_right _ _), Real.sqrt_eq_zero_of_nonpos (show -x ≤ 0 by linarith),
      max_eq_right (show 0 - a ≤ 0 by linarith), sub_zero]
  · rw [shrink_of_nonpos hx ha, sroot_of_nonpos (by linarith [posSq_nonneg (Real.sqrt (-x) - a)]),
      neg_neg, posSq, Real.sqrt_sq (le_max_right _ _), Real.sqrt_eq_zero_of_nonpos hx,
      max_eq_right (show 0 - a ≤ 0 by linarith), zero_sub]

private lemma max_max_sub_zero (u : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    max (max u 0 - b) 0 = max (u - b) 0 := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
  · rw [max_eq_right hu, max_eq_right (by linarith), max_eq_right (by linarith)]

private lemma shrink_add (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shrink (shrink x a) b = shrink x (a + b) := by
  rcases le_total 0 x with hx | hx
  · rw [shrink_of_nonneg hx ha, shrink_of_nonneg (posSq_nonneg _) hb,
      shrink_of_nonneg hx (by linarith)]
    unfold posSq
    rw [Real.sqrt_sq (le_max_right _ _), max_max_sub_zero _ hb, sub_sub]
  · rw [shrink_of_nonpos hx ha,
      shrink_of_nonpos (by linarith [posSq_nonneg (Real.sqrt (-x) - a)]) hb,
      shrink_of_nonpos hx (by linarith), neg_neg]
    unfold posSq
    rw [Real.sqrt_sq (le_max_right _ _), max_max_sub_zero _ hb, sub_sub]

private lemma a_nonneg {y t : ℝ} (hy : 1 < y) (ht0 : 0 ≤ t) (ht : t ≤ Real.log y) :
    0 ≤ y * (1 - Real.exp (-t)) - t := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : Real.exp t ≤ y := by
    rw [← Real.exp_log (by linarith : 0 < y)]
    exact Real.exp_le_exp.mpr ht
  have h3 : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp t * (1 - Real.exp (-t)) ≤ y * (1 - Real.exp (-t)) :=
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h3)
  have h5 : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

private lemma y_mul_exp_le_one {y t : ℝ} (hy : y ≤ 1) (ht : 0 ≤ t) :
    y * Real.exp (-t) ≤ 1 := by
  have hexp_le : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  rcases le_total 0 y with hy0 | hy0
  · calc
      y * Real.exp (-t) ≤ 1 * 1 := mul_le_mul hy hexp_le (le_of_lt (Real.exp_pos _)) zero_le_one
      _ = 1 := one_mul 1
  · have hnp : y * Real.exp (-t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy0 (le_of_lt (Real.exp_pos _))
    linarith

private lemma flow_continuousOn :
    ContinuousOn (Function.uncurry flow) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hcont : Continuous (Function.uncurry flow) := by
    have hz0 : Continuous (fun p : S2 × ℝ => p.1 0) :=
      (continuous_apply (0 : Fin 2)).comp continuous_fst
    have hz1 : Continuous (fun p : S2 × ℝ => p.1 1) :=
      (continuous_apply (1 : Fin 2)).comp continuous_fst
    have hT : Continuous (fun p : S2 × ℝ => crossTime (p.1 1)) :=
      (hz1.max continuous_const).log fun p =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right (p.1 1) 1))
    have ht₁ : Continuous (fun p : S2 × ℝ => min p.2 (crossTime (p.1 1))) :=
      continuous_snd.min hT
    have ht₂ : Continuous (fun p : S2 × ℝ => p.2 - min p.2 (crossTime (p.1 1))) :=
      continuous_snd.sub ht₁
    have hy₁ : Continuous (fun p : S2 × ℝ => p.1 1 * Real.exp (-(min p.2 (crossTime (p.1 1))))) :=
      hz1.mul (Real.continuous_exp.comp ht₁.neg)
    have ha : Continuous (fun p : S2 × ℝ =>
        p.1 1 * (1 - Real.exp (-(min p.2 (crossTime (p.1 1))))) - min p.2 (crossTime (p.1 1))) :=
      (hz1.mul (continuous_const.sub (Real.continuous_exp.comp ht₁.neg))).sub ht₁
    have hsh : Continuous (fun p : S2 × ℝ =>
        shrink (p.1 0) (p.1 1 * (1 - Real.exp (-(min p.2 (crossTime (p.1 1))))) -
          min p.2 (crossTime (p.1 1)))) := by
      unfold shrink posSq
      refine Continuous.sub ?_ ?_
      · exact (continuous_pow 2).comp (((Real.continuous_sqrt.comp hz0).sub ha).max continuous_const)
      · exact (continuous_pow 2).comp
          (((Real.continuous_sqrt.comp hz0.neg).sub ha).max continuous_const)
    have h0 : Continuous (fun p : S2 × ℝ => (Function.uncurry flow p) 0) := by
      have hexp : Continuous (fun p : S2 × ℝ =>
          Real.exp ((p.2 - min p.2 (crossTime (p.1 1))) -
            (p.1 1 * Real.exp (-(min p.2 (crossTime (p.1 1))))) *
              (1 - Real.exp (-(p.2 - min p.2 (crossTime (p.1 1))))))) :=
        Real.continuous_exp.comp (ht₂.sub (hy₁.mul (continuous_const.sub (Real.continuous_exp.comp ht₂.neg))))
      simp only [Function.uncurry, flow, Matrix.cons_val_zero]
      exact hsh.mul hexp
    have h1 : Continuous (fun p : S2 × ℝ => (Function.uncurry flow p) 1) := by
      simp only [Function.uncurry, flow, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hz1.mul (Real.continuous_exp.comp continuous_snd.neg)
    exact continuous_pi (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
  exact hcont.continuousOn

private lemma flow_zero (z : S2) : flow z 0 = z := by
  have hT : 0 ≤ crossTime (z 1) := Real.log_nonneg (le_max_right (z 1) 1)
  ext i
  fin_cases i
  · simp [flow, min_eq_left hT, shrink_zero]
  · simp [flow]

private lemma flow_of_le_one {z : S2} {t : ℝ} (hy : z 1 ≤ 1) (ht : 0 ≤ t) :
    flow z t = ![z 0 * Real.exp (t - z 1 * (1 - Real.exp (-t))), z 1 * Real.exp (-t)] := by
  have hT : crossTime (z 1) = 0 := by
    unfold crossTime
    rw [max_eq_right hy, Real.log_one]
  ext i
  fin_cases i
  · simp [flow, hT, min_eq_right ht, shrink_zero]
  · simp [flow]

private lemma flow_of_gt_one_le {z : S2} {t : ℝ} (hy : 1 < z 1) (ht : t ≤ Real.log (z 1)) :
    flow z t = ![shrink (z 0) (z 1 * (1 - Real.exp (-t)) - t), z 1 * Real.exp (-t)] := by
  have hT : crossTime (z 1) = Real.log (z 1) := by
    unfold crossTime
    rw [max_eq_left (le_of_lt hy)]
  ext i
  fin_cases i
  · simp [flow, hT, min_eq_left ht]
  · simp [flow]

private lemma flow_of_gt_one_ge {z : S2} {t : ℝ} (hy : 1 < z 1) (ht : Real.log (z 1) ≤ t) :
    flow z t =
      ![shrink (z 0) (z 1 - 1 - Real.log (z 1)) *
          Real.exp ((t - Real.log (z 1)) - (1 - Real.exp (-(t - Real.log (z 1))))),
        z 1 * Real.exp (-t)] := by
  have hy_pos : 0 < z 1 := by linarith
  have hT : crossTime (z 1) = Real.log (z 1) := by
    unfold crossTime
    rw [max_eq_left (le_of_lt hy)]
  have hexp : z 1 * Real.exp (-Real.log (z 1)) = 1 := by
    rw [Real.exp_neg, Real.exp_log hy_pos, mul_inv_cancel₀ (ne_of_gt hy_pos)]
  have ha : z 1 * (1 - Real.exp (-Real.log (z 1))) - Real.log (z 1) =
      z 1 - 1 - Real.log (z 1) := by
    rw [mul_sub, mul_one, hexp]
  ext i
  fin_cases i
  · simp [flow, hT, min_eq_right ht, hexp, ha]
  · simp [flow]

private lemma flow_semigroup (z : S2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (flow z s) t = flow z (s + t) := by
  have hcoord1 : (flow (flow z s) t) 1 = (flow z (s + t)) 1 := by
    simp only [flow, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hcoord0 : (flow (flow z s) t) 0 = (flow z (s + t)) 0 := by
    rcases le_or_gt (z 1) 1 with hy | hy
    · have hy' : (flow z s) 1 ≤ 1 := by
        simp only [flow, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact y_mul_exp_le_one hy hs
      rw [flow_of_le_one hy' ht, flow_of_le_one hy hs, flow_of_le_one hy (by linarith)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      have hmul : z 1 * Real.exp (-s) * (1 - Real.exp (-t)) =
          z 1 * Real.exp (-s) - z 1 * Real.exp (-(s + t)) := by
        rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add, show -s + -t = -(s + t) by ring]
      linarith
    · have hy_pos : 0 < z 1 := by linarith
      have hy'_eq : (flow z s) 1 = z 1 * Real.exp (-s) := by simp [flow]
      have hlog_y' : Real.log ((flow z s) 1) = Real.log (z 1) - s := by
        rw [hy'_eq, Real.log_mul (ne_of_gt hy_pos) (ne_of_gt (Real.exp_pos (-s))), Real.log_exp]
        ring
      rcases le_or_gt (s + t) (Real.log (z 1)) with hst | hst
      · have hs_le : s ≤ Real.log (z 1) := by linarith
        rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
        · have ht0 : t = 0 := by linarith
          subst ht0
          rw [flow_zero, add_zero]
        · have hy'_gt : 1 < (flow z s) 1 := by
            rw [hy'_eq, ← Real.exp_log hy_pos, ← Real.exp_add]
            have hpos : 0 < Real.log (z 1) + -s := by linarith
            exact Real.one_lt_exp_iff.mpr hpos
          have ht_le : t ≤ Real.log ((flow z s) 1) := by linarith
          rw [flow_of_gt_one_le hy'_gt ht_le, flow_of_gt_one_le hy hs_le,
            flow_of_gt_one_le hy hst]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have ha1 : 0 ≤ z 1 * (1 - Real.exp (-s)) - s := a_nonneg hy hs hs_le
          have ha2 : 0 ≤ z 1 * Real.exp (-s) * (1 - Real.exp (-t)) - t := by
            simpa [hy'_eq] using a_nonneg hy'_gt ht ht_le
          rw [shrink_add (z 0) ha1 ha2]
          congr 1
          have hmul : z 1 * Real.exp (-s) * (1 - Real.exp (-t)) =
              z 1 * Real.exp (-s) - z 1 * Real.exp (-(s + t)) := by
            rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add, show -s + -t = -(s + t) by ring]
          linarith
      · rcases le_or_gt s (Real.log (z 1)) with hs_le | hs_gt
        · rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
          · have hy'_eq1 : (flow z s) 1 = 1 := by
              rw [hy'_eq, hs_eq, Real.exp_neg, Real.exp_log hy_pos, mul_inv_cancel₀ (ne_of_gt hy_pos)]
            rw [flow_of_le_one (le_of_eq hy'_eq1) ht, flow_of_gt_one_ge hy (le_of_eq hs_eq.symm),
              flow_of_gt_one_ge hy (le_of_lt hst)]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hs_eq]
            have h1 : z 1 * Real.exp (-Real.log (z 1)) = 1 := by
              rw [Real.exp_neg, Real.exp_log hy_pos, mul_inv_cancel₀ (ne_of_gt hy_pos)]
            simp [h1]
          · have hy'_gt : 1 < (flow z s) 1 := by
              rw [hy'_eq, ← Real.exp_log hy_pos, ← Real.exp_add]
              exact Real.one_lt_exp_iff.mpr (by linarith)
            have ht_ge : Real.log ((flow z s) 1) ≤ t := by linarith
            rw [flow_of_gt_one_ge hy'_gt ht_ge, flow_of_gt_one_le hy hs_le,
              flow_of_gt_one_ge hy (le_of_lt hst)]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have hlog_exp : Real.log (z 1 * Real.exp (-s)) = Real.log (z 1) - s := by
              rw [← hy'_eq, hlog_y']
            rw [hlog_exp]
            have ha1 : 0 ≤ z 1 * (1 - Real.exp (-s)) - s := a_nonneg hy hs hs_le
            have ha2 : 0 ≤ z 1 * Real.exp (-s) - 1 - (Real.log (z 1) - s) := by
              have htmp := a_nonneg hy'_gt (by linarith : 0 ≤ Real.log ((flow z s) 1)) le_rfl
              rw [hy'_eq, hlog_exp] at htmp
              have hprod : z 1 * Real.exp (-s) * Real.exp (-(Real.log (z 1) - s)) = 1 := by
                rw [mul_assoc, ← Real.exp_add, show -s + -(Real.log (z 1) - s) = -Real.log (z 1) by ring,
                  Real.exp_neg, Real.exp_log hy_pos, mul_inv_cancel₀ (ne_of_gt hy_pos)]
              rw [mul_sub, mul_one, hprod] at htmp
              exact htmp
            rw [shrink_add (z 0) ha1 ha2]
            have harg : t - (Real.log (z 1) - s) = s + t - Real.log (z 1) := by ring
            rw [harg]
            congr 1
            congr 1
            ring
        · have hy'_le : (flow z s) 1 ≤ 1 := by
            rw [hy'_eq, ← Real.exp_log hy_pos, ← Real.exp_add]
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (by linarith)
          rw [flow_of_le_one hy'_le ht, flow_of_gt_one_ge hy (le_of_lt hs_gt),
            flow_of_gt_one_ge hy (by linarith)]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          have hy'_exp : z 1 * Real.exp (-s) = Real.exp (-(s - Real.log (z 1))) := by
            conv_lhs => rw [← Real.exp_log hy_pos, ← Real.exp_add]
            congr 1
            ring
          rw [hy'_exp]
          have hmul : Real.exp (-(s - Real.log (z 1))) * (1 - Real.exp (-t)) =
              Real.exp (-(s - Real.log (z 1))) - Real.exp (-(s + t - Real.log (z 1))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]
            congr 2
            ring
          linarith
  ext i
  fin_cases i
  · exact hcoord0
  · exact hcoord1

private lemma hasDerivAt_posSq (u : ℝ) : HasDerivAt posSq (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : posSq =ᶠ[𝓝 u] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      exact posSq_of_nonpos (le_of_lt hv)
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * max u 0) u := by
      rw [max_eq_right (le_of_lt hu), mul_zero]
      exact hasDerivAt_const u (0 : ℝ)
    exact h0.congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt posSq 0 (Set.Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun v hv => posSq_of_nonpos hv) (posSq_of_nonpos le_rfl)
    have hright : HasDerivWithinAt posSq 0 (Set.Ici 0) 0 := by
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2) 0 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).fun_pow 2
      refine hsq.hasDerivWithinAt.congr (fun v hv => by simp [posSq, max_eq_left (Set.mem_Ici.mp hv)])
        (by simp [posSq])
    have hunion : HasDerivWithinAt posSq 0 Set.univ 0 := by
      rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
      exact hleft.union hright
    rw [max_self, mul_zero]
    exact (hasDerivWithinAt_univ.mp hunion)
  · have hev : posSq =ᶠ[𝓝 u] fun v : ℝ => v ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      simp [posSq, max_eq_left (le_of_lt (Set.mem_Ioi.mp hv))]
    have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * max u 0) u := by
      rw [max_eq_left (le_of_lt hu)]
      simpa using (hasDerivAt_id' u).fun_pow 2
    exact hsq.congr_of_eventuallyEq hev

private lemma hasDerivAt_expPhase (c y₀ t₀ t : ℝ) :
    HasDerivAt
      (fun s : ℝ => c * Real.exp ((s - t₀) - y₀ * (1 - Real.exp (-(s - t₀)))))
      ((1 - y₀ * Real.exp (-(t - t₀))) *
        (c * Real.exp ((t - t₀) - y₀ * (1 - Real.exp (-(t - t₀)))))) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - t₀) 1 t := by
    simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t t₀)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s - t₀)))
      (Real.exp (-(t - t₀)) * (-1)) t := h1.fun_neg.exp
  have h3 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(s - t₀)))
      (-(Real.exp (-(t - t₀)) * (-1))) t := h2.const_sub 1
  have h4 : HasDerivAt (fun s : ℝ => (s - t₀) - y₀ * (1 - Real.exp (-(s - t₀))))
      (1 - y₀ * (-(Real.exp (-(t - t₀)) * (-1)))) t := h1.fun_sub (h3.const_mul y₀)
  have h5 := (h4.exp).const_mul c
  refine h5.congr_deriv ?_
  ring

private lemma hasDerivAt_shrinkPhase (x y t : ℝ) :
    HasDerivAt
      (fun s : ℝ => shrink x (y * (1 - Real.exp (-s)) - s))
      (-2 * (y * Real.exp (-t) - 1) *
        (max (Real.sqrt x - (y * (1 - Real.exp (-t)) - t)) 0 -
          max (Real.sqrt (-x) - (y * (1 - Real.exp (-t)) - t)) 0)) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id' t).fun_neg.exp
  have ha : HasDerivAt (fun s : ℝ => y * (1 - Real.exp (-s)) - s)
      (y * (-(Real.exp (-t) * (-1))) - 1) t :=
    ((hexp.const_sub 1).const_mul y).fun_sub (hasDerivAt_id' t)
  have hpos := (hasDerivAt_posSq (Real.sqrt x - (y * (1 - Real.exp (-t)) - t))).comp t
    (ha.const_sub (Real.sqrt x))
  have hneg := (hasDerivAt_posSq (Real.sqrt (-x) - (y * (1 - Real.exp (-t)) - t))).comp t
    (ha.const_sub (Real.sqrt (-x)))
  have hdiff : HasDerivAt (fun s : ℝ => shrink x (y * (1 - Real.exp (-s)) - s))
      (2 * max (Real.sqrt x - (y * (1 - Real.exp (-t)) - t)) 0 *
          (-(y * (-(Real.exp (-t) * (-1))) - 1)) -
        2 * max (Real.sqrt (-x) - (y * (1 - Real.exp (-t)) - t)) 0 *
          (-(y * (-(Real.exp (-t) * (-1))) - 1))) t :=
    hpos.fun_sub hneg
  refine hdiff.congr_deriv ?_
  ring

private lemma flow_deriv (z : S2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (flow z) (vecField (flow z t)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
  constructor
  · rcases le_or_gt (z 1) 1 with hy | hy
    · have hd := (hasDerivAt_expPhase (z 0) (z 1) 0 t).hasDerivWithinAt (s := Set.Ici 0)
      have hcongr : ∀ s ∈ Set.Ici (0 : ℝ), (flow z s) 0 =
          z 0 * Real.exp ((s - 0) - z 1 * (1 - Real.exp (-(s - 0)))) := fun s hs => by
        rw [flow_of_le_one hy hs]
        simp
      have hd' := hd.congr hcongr (hcongr t ht)
      refine hd'.congr_deriv ?_
      have hyt : (flow z t) 1 ≤ 1 := by
        simp only [flow, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact y_mul_exp_le_one hy ht
      simp only [vecField, Matrix.cons_val_zero, if_pos hyt]
      rw [flow_of_le_one hy ht]
      simp
    · have hy_pos : 0 < z 1 := by linarith
      rcases lt_trichotomy t (Real.log (z 1)) with hlt | heq | hgt
      · have hd := (hasDerivAt_shrinkPhase (z 0) (z 1) t).hasDerivWithinAt (s := Set.Ici 0)
        have hev : (fun s => (flow z s) 0) =ᶠ[𝓝[Set.Ici 0] t]
            fun s => shrink (z 0) (z 1 * (1 - Real.exp (-s)) - s) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
          rw [flow_of_gt_one_le hy (le_of_lt hs)]
          simp
        have hval : (flow z t) 0 = shrink (z 0) (z 1 * (1 - Real.exp (-t)) - t) := by
          rw [flow_of_gt_one_le hy (le_of_lt hlt)]
          simp
        have hd' := hd.congr_of_eventuallyEq hev hval
        refine hd'.congr_deriv ?_
        have hyt : ¬ ((flow z t) 1 ≤ 1) := by
          rw [not_le]
          simp only [flow, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [← Real.exp_log hy_pos, ← Real.exp_add]
          exact Real.one_lt_exp_iff.mpr (by linarith)
        have ha_nn : 0 ≤ z 1 * (1 - Real.exp (-t)) - t := a_nonneg hy ht (le_of_lt hlt)
        simp only [vecField, Matrix.cons_val_zero, if_neg hyt]
        rw [flow_of_gt_one_le hy (le_of_lt hlt)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sroot_shrink ha_nn]
      · subst heq
        have hexp_log : z 1 * Real.exp (-Real.log (z 1)) = 1 := by
          rw [Real.exp_neg, Real.exp_log hy_pos, mul_inv_cancel₀ (ne_of_gt hy_pos)]
        have hleft : HasDerivWithinAt (fun s => (flow z s) 0) 0
            (Set.Icc 0 (Real.log (z 1))) (Real.log (z 1)) := by
          have hd := (hasDerivAt_shrinkPhase (z 0) (z 1) (Real.log (z 1))).hasDerivWithinAt
            (s := Set.Icc 0 (Real.log (z 1)))
          have h0 : (-2 * (z 1 * Real.exp (-Real.log (z 1)) - 1) *
              (max (Real.sqrt (z 0) - (z 1 * (1 - Real.exp (-Real.log (z 1))) - Real.log (z 1))) 0 -
                max (Real.sqrt (-z 0) - (z 1 * (1 - Real.exp (-Real.log (z 1))) - Real.log (z 1))) 0))
              = 0 := by
            rw [hexp_log]
            ring
          refine (hd.congr_deriv h0).congr (fun s hs => ?_) ?_
          · rw [flow_of_gt_one_le hy hs.2]; simp
          · rw [flow_of_gt_one_le hy le_rfl]; simp
        have hright : HasDerivWithinAt (fun s => (flow z s) 0) 0
            (Set.Ici (Real.log (z 1))) (Real.log (z 1)) := by
          have hd := (hasDerivAt_expPhase (shrink (z 0) (z 1 - 1 - Real.log (z 1))) 1
            (Real.log (z 1)) (Real.log (z 1))).hasDerivWithinAt (s := Set.Ici (Real.log (z 1)))
          have h0 : ((1 - 1 * Real.exp (-(Real.log (z 1) - Real.log (z 1)))) *
              (shrink (z 0) (z 1 - 1 - Real.log (z 1)) *
                Real.exp ((Real.log (z 1) - Real.log (z 1)) -
                  1 * (1 - Real.exp (-(Real.log (z 1) - Real.log (z 1))))))) = 0 := by
            simp
          refine (hd.congr_deriv h0).congr (fun s hs => ?_) ?_
          · rw [flow_of_gt_one_ge hy hs]; simp
          · rw [flow_of_gt_one_ge hy le_rfl]; simp
        have hunion : HasDerivWithinAt (fun s => (flow z s) 0) 0 (Set.Ici 0) (Real.log (z 1)) := by
          rw [← Set.Icc_union_Ici_eq_Ici (Real.log_nonneg (le_of_lt hy))]
          exact hleft.union hright
        refine hunion.congr_deriv ?_
        have hyt : (flow z (Real.log (z 1))) 1 = 1 := by
          simp only [flow, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact hexp_log
        simp [vecField, hyt]
      · have hd := (hasDerivAt_expPhase (shrink (z 0) (z 1 - 1 - Real.log (z 1))) 1
          (Real.log (z 1)) t).hasDerivWithinAt (s := Set.Ici 0)
        have hev : (fun s => (flow z s) 0) =ᶠ[𝓝[Set.Ici 0] t]
            fun s => shrink (z 0) (z 1 - 1 - Real.log (z 1)) *
              Real.exp ((s - Real.log (z 1)) - 1 * (1 - Real.exp (-(s - Real.log (z 1))))) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
          rw [flow_of_gt_one_ge hy (le_of_lt hs)]
          simp
        have hval : (flow z t) 0 = shrink (z 0) (z 1 - 1 - Real.log (z 1)) *
            Real.exp ((t - Real.log (z 1)) - 1 * (1 - Real.exp (-(t - Real.log (z 1))))) := by
          rw [flow_of_gt_one_ge hy (le_of_lt hgt)]
          simp
        have hd' := hd.congr_of_eventuallyEq hev hval
        refine hd'.congr_deriv ?_
        have hyt_eq : z 1 * Real.exp (-t) = Real.exp (-(t - Real.log (z 1))) := by
          conv_lhs => rw [← Real.exp_log hy_pos, ← Real.exp_add]
          congr 1
          ring
        have hyt_le : (flow z t) 1 ≤ 1 := by
          simp only [flow, Matrix.cons_val_one, Matrix.cons_val_zero, hyt_eq]
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith)
        simp only [vecField, Matrix.cons_val_zero, if_pos hyt_le]
        rw [flow_of_gt_one_ge hy (le_of_lt hgt)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hyt_eq, one_mul]
  · have h1 : HasDerivAt (fun s : ℝ => z 1 * Real.exp (-s)) (-(z 1 * Real.exp (-t))) t := by
      have hd := ((hasDerivAt_id' t).fun_neg.exp).const_mul (z 1)
      refine hd.congr_deriv ?_
      ring
    simpa [flow, vecField] using h1.hasDerivWithinAt (s := Set.Ici 0)

private def lyap (z : S2) : ℝ :=
  2 * (z 1) ^ 2 - (z 0) ^ 2 / (1 + (z 0) ^ 2)

private lemma exists_lyapunov :
    ∃ V : S2 → ℝ, ∀ z : S2,
      ∃ dV : S2 →L[ℝ] ℝ, HasFDerivAt V dV z ∧ (vecField z ≠ 0 → dV (vecField z) < 0) := by
  refine ⟨lyap, fun z => ?_⟩
  let x := z 0
  let y := z 1
  have hden : (1 + x ^ 2) ≠ 0 := by positivity
  let dV : S2 →L[ℝ] ℝ :=
    (4 * y) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2) -
      (2 * x / (1 + x ^ 2) ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
  refine ⟨dV, ?_, ?_⟩
  · have h1d : HasDerivAt (fun r : ℝ => 2 * r ^ 2) (4 * y) y := by
      have hd := ((hasDerivAt_id' y).fun_pow 2).const_mul 2
      refine hd.congr_deriv ?_
      ring
    have h0d : HasDerivAt (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id' x).fun_pow 2
      have hden_d : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add hnum
      have hdiv := hnum.fun_div hden_d hden
      refine hdiv.congr_deriv ?_
      ring
    have hf1 : HasFDerivAt (fun w : S2 => 2 * (w 1) ^ 2)
        ((4 * y) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) z := by
      change HasFDerivAt
        ((fun r : ℝ => 2 * r ^ 2) ∘
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))) _ z
      exact h1d.comp_hasFDerivAt z
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt
    have hf0 : HasFDerivAt (fun w : S2 => (w 0) ^ 2 / (1 + (w 0) ^ 2))
        ((2 * x / (1 + x ^ 2) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) z := by
      change HasFDerivAt
        ((fun r : ℝ => r ^ 2 / (1 + r ^ 2)) ∘
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))) _ z
      exact h0d.comp_hasFDerivAt z
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt
    exact hf1.fun_sub hf0
  · intro hne
    have hval : dV (vecField z) =
        4 * y * (vecField z 1) - (2 * x / (1 + x ^ 2) ^ 2) * (vecField z 0) := by
      simp [dV, ContinuousLinearMap.proj]
    rw [hval]
    rcases le_or_gt y 1 with hy | hy
    · have hf0 : vecField z 0 = (1 - y) * x := by simp [vecField, x, y, hy]
      have hf1 : vecField z 1 = -y := by simp [vecField, y]
      rw [hf0, hf1]
      have hterm1 : 0 ≤ 2 * x ^ 2 * (1 - y) / (1 + x ^ 2) ^ 2 := by
        have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy
        positivity
      have hrew : 4 * y * -y - 2 * x / (1 + x ^ 2) ^ 2 * ((1 - y) * x) =
          -(4 * y ^ 2 + 2 * x ^ 2 * (1 - y) / (1 + x ^ 2) ^ 2) := by ring
      rw [hrew]
      by_cases hy0 : y = 0
      · have hx0 : x ≠ 0 := by
          intro hx0
          apply hne
          ext i
          fin_cases i
          · simp [vecField, x, y, hx0, hy0]
          · simp [vecField, y, hy0]
        have hpos : 0 < 2 * x ^ 2 * (1 - y) / (1 + x ^ 2) ^ 2 := by
          rw [hy0]
          have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
          positivity
        rw [hy0] at hpos ⊢
        simp only [zero_pow two_ne_zero, mul_zero, zero_add]
        linarith
      · have hysq : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
        linarith
    · have hnot : ¬ (z 1 ≤ 1) := not_le.mpr hy
      have hf0 : vecField z 0 = -2 * (y - 1) * sroot x := by simp [vecField, x, y, hnot]
      have hf1 : vecField z 1 = -y := by simp [vecField, y]
      rw [hf0, hf1]
      have hxsr : x * sroot x = |x| * Real.sqrt |x| := by
        rcases le_total 0 x with hx | hx
        · rw [sroot_of_nonneg hx, abs_of_nonneg hx]
        · rw [sroot_of_nonpos hx, abs_of_nonpos hx]
          ring
      have hrt : Real.sqrt |x| ≤ 1 + |x| := by
        have hsq : Real.sqrt |x| * Real.sqrt |x| = |x| := Real.mul_self_sqrt (abs_nonneg x)
        have hnn : 0 ≤ Real.sqrt |x| := Real.sqrt_nonneg |x|
        have habs : 0 ≤ |x| := abs_nonneg x
        nlinarith
      have hbound : |x| * Real.sqrt |x| ≤ (1 + x ^ 2) ^ 2 := by
        have h1 : |x| * Real.sqrt |x| ≤ |x| * (1 + |x|) :=
          mul_le_mul_of_nonneg_left hrt (abs_nonneg x)
        have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith [sq_nonneg (|x| - 1), sq_nonneg (x ^ 2)]
      have hdiv_le : x * sroot x / (1 + x ^ 2) ^ 2 ≤ 1 := by
        rw [hxsr, div_le_one (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2)]
        exact hbound
      have hrew : 4 * y * -y - 2 * x / (1 + x ^ 2) ^ 2 * (-2 * (y - 1) * sroot x) =
          4 * (y - 1) * (x * sroot x / (1 + x ^ 2) ^ 2) - 4 * y ^ 2 := by ring
      rw [hrew]
      have hmul : 4 * (y - 1) * (x * sroot x / (1 + x ^ 2) ^ 2) ≤ 4 * (y - 1) * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le (by linarith)
      linarith [hmul, sq_nonneg (y - 1 / 2)]

private lemma unstable_zero : OMA.S_mo_159109.IsUnstableEquilibrium vecField 0 := by
  have hf0 : vecField 0 = 0 := by
    ext i
    fin_cases i <;> simp [vecField]
  let p0 : S2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let p1 : S2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)
  let D : S2 →L[ℝ] S2 := ContinuousLinearMap.pi ![p0, -p1]
  have hD_fderiv : HasFDerivAt vecField D 0 := by
    let g : S2 → S2 := fun z => ![(1 - z 1) * z 0, -z 1]
    have hg : HasFDerivAt g D 0 := by
      refine hasFDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [Matrix.cons_val_zero]
        have hsub : HasFDerivAt (fun z : S2 => 1 - z 1) (-p1) 0 :=
          (hasFDerivAt_apply (1 : Fin 2) (0 : S2)).const_sub 1
        have hmul := hsub.fun_mul (hasFDerivAt_apply (0 : Fin 2) (0 : S2))
        refine hmul.congr_fderiv ?_
        ext u
        simp [p0, p1]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (hasFDerivAt_apply (1 : Fin 2) (0 : S2)).fun_neg
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : S2) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hz1 : z 1 ≤ 1 := by
      have hd : dist (z 1) ((0 : S2) 1) < 1 / 2 :=
        lt_of_le_of_lt (dist_le_pi_dist z 0 (1 : Fin 2)) (Metric.mem_ball.mp hz)
      rw [Pi.zero_apply, Real.dist_eq, sub_zero] at hd
      linarith [(le_abs_self (z 1)).trans (le_of_lt hd)]
    ext i
    fin_cases i <;> simp [vecField, g, hz1]
  let v : S2 := ![1, 0]
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congr_fun h (0 : Fin 2)
    norm_num [v] at h0
  refine ⟨hf0, D, 1, 0, v, 0, hD_fderiv, zero_lt_one, Or.inl hv_ne, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [D, p0, p1, v]
  · ext i
    fin_cases i <;> simp [D, p0, p1, v]

private lemma omegaLimit_of_box {z : S2} (hz0 : z 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (hz1 : z 1 ∈ Set.Ioo (4 : ℝ) 5) :
    OMA.S_mo_159109.IsOmegaLimitPoint (flow z) 0 := by
  have hy_gt : 1 < z 1 := by linarith [hz1.1]
  have hy_pos : 0 < z 1 := by linarith
  have hlog : Real.log (z 1) ≤ z 1 / 2 := by
    have h1 : Real.log (z 1 / 2) ≤ z 1 / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hmul : z 1 = (z 1 / 2) * 2 := by ring
    rw [hmul, Real.log_mul (by linarith) (by norm_num)]
    linarith
  have ha_ge : 1 ≤ z 1 - 1 - Real.log (z 1) := by linarith [hz1.1]
  have hsh0 : shrink (z 0) (z 1 - 1 - Real.log (z 1)) = 0 := by
    have hs1 : Real.sqrt (z 0) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_lt hz0.2)
    have hs2 : Real.sqrt (-z 0) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [hz0.1])
    unfold shrink
    rw [posSq_of_nonpos (by linarith), posSq_of_nonpos (by linarith), sub_self]
  intro T ε hε
  let t : ℝ := max (max 0 T) (max (Real.log (z 1)) (Real.log (z 1 / ε) + 1))
  have ht_T : max 0 T ≤ t := le_max_left _ _
  have ht_log : Real.log (z 1) ≤ t :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have ht_eps : Real.log (z 1 / ε) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨t, ht_T, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [flow_of_gt_one_ge hy_gt ht_log, hsh0, zero_mul]
  fin_cases i
  · simpa using hε
  · change dist (z 1 * Real.exp (-t)) 0 < ε
    rw [Real.dist_eq, sub_zero]
    have hpos : 0 < z 1 * Real.exp (-t) := mul_pos hy_pos (Real.exp_pos (-t))
    rw [abs_of_pos hpos]
    have hexp_lt : Real.exp (-t) < Real.exp (-Real.log (z 1 / ε)) :=
      Real.exp_lt_exp.mpr (neg_lt_neg ht_eps)
    rw [Real.exp_neg (Real.log (z 1 / ε)), Real.exp_log (div_pos hy_pos hε), inv_div] at hexp_lt
    calc
      z 1 * Real.exp (-t) < z 1 * (ε / z 1) := mul_lt_mul_of_pos_left hexp_lt hy_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hy_pos)

private lemma refutation :
    ¬ (∀ (n : ℕ) (f : OMA.S_mo_159109.State n → OMA.S_mo_159109.State n)
        (φ : OMA.S_mo_159109.State n → ℝ → OMA.S_mo_159109.State n),
        ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Set.Ici (0 : ℝ)) →
        (∀ x, φ x 0 = x) →
        (∀ (x : OMA.S_mo_159109.State n) (s t : ℝ), 0 ≤ s → 0 ≤ t → φ (φ x s) t = φ x (s + t)) →
        (∀ (x : OMA.S_mo_159109.State n) (t : ℝ), 0 ≤ t →
          HasDerivWithinAt (φ x) (f (φ x t)) (Set.Ici 0) t) →
        (∃ V : OMA.S_mo_159109.State n → ℝ, ∀ x : OMA.S_mo_159109.State n,
          ∃ dV : OMA.S_mo_159109.State n →L[ℝ] ℝ, HasFDerivAt V dV x ∧ (f x ≠ 0 → dV (f x) < 0)) →
        volume {x : OMA.S_mo_159109.State n | ∃ p : OMA.S_mo_159109.State n,
          OMA.S_mo_159109.IsUnstableEquilibrium f p ∧
          OMA.S_mo_159109.IsOmegaLimitPoint (φ x) p} = 0) := by
  intro hmain
  have hvol0 := hmain 2 vecField flow flow_continuousOn flow_zero flow_semigroup
    flow_deriv exists_lyapunov
  let a : S2 := ![-1, 4]
  let b : S2 := ![1, 5]
  let B : Set S2 := Set.univ.pi fun i => Set.Ioo (a i) (b i)
  have hsub : B ⊆ {x : S2 | ∃ p : S2,
      OMA.S_mo_159109.IsUnstableEquilibrium vecField p ∧
      OMA.S_mo_159109.IsOmegaLimitPoint (flow x) p} := by
    intro z hz
    have hz0 : z 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
      simpa [a, b] using Set.mem_pi.mp hz (0 : Fin 2) (Set.mem_univ _)
    have hz1 : z 1 ∈ Set.Ioo (4 : ℝ) 5 := by
      simpa [a, b] using Set.mem_pi.mp hz (1 : Fin 2) (Set.mem_univ _)
    exact ⟨0, unstable_zero, omegaLimit_of_box hz0 hz1⟩
  have hB0 : volume B = 0 := le_antisymm ((measure_mono hsub).trans hvol0.le) zero_le
  have hB_pos : volume B = ENNReal.ofReal 2 := by
    dsimp only [B]
    rw [Real.volume_pi_Ioo, Fin.prod_univ_two]
    have h0 : b 0 - a 0 = 2 := by norm_num [a, b]
    have h1 : b 1 - a 1 = 1 := by norm_num [a, b]
    rw [h0, h1, ENNReal.ofReal_one, mul_one]
  rw [hB_pos] at hB0
  have hne : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact hne hB0

end

end OMA.S_mo_159109_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) :=
  OMA.S_mo_159109_Proof.refutation

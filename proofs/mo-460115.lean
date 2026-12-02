import OMAStatements.S_mo_460115

/-!
# Proof of MathOverflow 460115

If `c ≥ 0` on a neighborhood of `x₀` with `c x₀ = 0`, then `y x = b x + √(c x)` defines a
continuous local branch through `(x₀, b x₀)` solving `(y x - b x)^2 - c x = 0`; conversely, any
local solution forces `c x = (y x - b x)^2 ≥ 0` near `x₀`. For the second part, `yPlus = sin`
and `yMinus = -sin` are smooth, vanish at `0`, solve `y^2 - sin^2 = 0`, and are distinct on the
punctured interval `(-1, 1) \ {0}`.
-/

-- Credit: @Oceanswave

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  constructor
  · intro b c x₀ hb hc hc0
    constructor
    · intro hnonneg
      refine ⟨fun x => b x + Real.sqrt (c x), hb.add (Real.continuous_sqrt.continuousAt.comp hc),
        by simp [hc0], ?_⟩
      filter_upwards [hnonneg] with x hx
      rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, _, _, heq⟩
      filter_upwards [heq] with x hx
      have hsq : c x = (y x - b x) ^ 2 := by linarith
      rw [hsq]
      exact sq_nonneg _
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg,
      Real.sin_zero, by simp, fun x => ⟨sub_self _, by rw [neg_sq, sub_self]⟩, ?_⟩
    filter_upwards
      [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with x hx hne
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rcases lt_or_gt_of_ne (show x ≠ 0 from hne) with hneg | hpos
    · have hsin : 0 < Real.sin (-x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1])
      rw [Real.sin_neg] at hsin
      linarith
    · have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hx.2])
      linarith

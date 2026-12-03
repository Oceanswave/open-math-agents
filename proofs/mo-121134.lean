import OMAStatements.S_mo_121134
import Mathlib

-- Credit: @Oceanswave
/-! Near `k = 1`, `1 - k ^ 2 = -(1 + k) * (k - 1)` with `0 < 1 + k < 3`, so `(k - 1)⁻¹` is
dominated by `3 * |1 / (1 - k ^ 2)|` on the punctured neighborhood `(0, 2) \ {1}` of `1`.
Since `1 ∈ [1/2, 3/2]`, `not_intervalIntegrable_of_sub_inv_isBigO_punctured` rules out
interval integrability on `[1/2, 3/2]`. -/

namespace OMA.RefutB43_mo_121134

private lemma not_intervalIntegrable_inv_one_sub_sq :
    ¬ IntervalIntegrable (fun k : ℝ => 1 / (1 - k ^ 2)) MeasureTheory.volume (1 / 2) (3 / 2) := by
  have hbigO :
      Asymptotics.IsBigO (nhdsWithin (1 : ℝ) ({1}ᶜ))
        (fun x : ℝ => (x - 1)⁻¹) (fun k : ℝ => 1 / (1 - k ^ 2)) := by
    refine Asymptotics.IsBigO.of_bound (3 : ℝ) ?_
    have hmem : Set.Ioo (0 : ℝ) 2 ∩ ({1}ᶜ : Set ℝ) ∈ nhdsWithin (1 : ℝ) ({1}ᶜ) :=
      Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)))
        self_mem_nhdsWithin
    refine Filter.eventually_of_mem hmem ?_
    rintro k ⟨⟨hk0, hk2⟩, hk1⟩
    have hk1_ne : k - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hk1 (Set.mem_singleton_iff.mpr h))
    have habsk : 0 < |k - 1| := abs_pos.mpr hk1_ne
    have h1k : 0 < 1 + k := by linarith
    have h1k2 : |1 - k ^ 2| = (1 + k) * |k - 1| := by
      have hfac : 1 - k ^ 2 = -((1 + k) * (k - 1)) := by ring
      rw [hfac, abs_neg, abs_mul, abs_of_pos h1k]
    have hpos : 0 < |1 - k ^ 2| := by
      rw [h1k2]
      exact mul_pos h1k habsk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_div, abs_inv, abs_inv, ← div_eq_mul_inv,
      le_div_iff₀ hpos, h1k2, mul_comm (1 + k) |k - 1|, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt habsk), one_mul]
    linarith
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hbigO (by norm_num)
    (Set.mem_uIcc_of_le (by norm_num) (by norm_num))

end OMA.RefutB43_mo_121134

theorem OMA.solution : type_of% @OMA.S_mo_121134.main :=
  OMA.RefutB43_mo_121134.not_intervalIntegrable_inv_one_sub_sq

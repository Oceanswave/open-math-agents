import OMAStatements.S_mo_235223
import Mathlib

-- Credit: @Oceanswave

open MeasureTheory

open OMA.S_mo_235223 in
theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1 / 2)
  have hsub : Set.univ.pi (fun _ : Fin n => B) ⊆ config n d := by
    intro x hx
    have hmem : ∀ i : Fin n, ‖x i‖ < 1 / 2 := fun i => by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hx i (Set.mem_univ i)
    refine ⟨fun i => lt_trans (hmem i) (by norm_num), fun i j => ?_⟩
    calc
      ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le (x i) (x j)
      _ < 1 / 2 + 1 / 2 := add_lt_add (hmem i) (hmem j)
      _ = 1 := by norm_num
  have h1 : volume B ^ n ≤ volume (config n d) := by
    calc
      volume B ^ n = ∏ _i : Fin n, volume B := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = volume (Set.univ.pi fun _ : Fin n => B) :=
        (MeasureTheory.volume_pi_pi fun _ : Fin n => B).symm
      _ ≤ volume (config n d) := measure_mono hsub
  have hball : volume B =
      (1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by positivity), one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
  refine ⟨h1, ?_⟩
  rw [hball, mul_pow, ← pow_mul, mul_comm d n] at h1
  exact h1

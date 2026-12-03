import OMAStatements.S_mo_440333
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_440333 (H)

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  let f : ℕ → ℝ := fun n => if n = 1 then 1 else 0
  have hfin : (Function.support f).Finite := by
    refine (Set.finite_singleton (1 : ℕ)).subset ?_
    intro n hn
    simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hn ⊢
    by_contra hne
    exact hn (by simp only [f, if_neg hne])
  have hH1_0 : H f 0 = 1 := by
    change (∑' n : ℕ, f (0 + n)) = 1
    rw [tsum_eq_single (1 : ℕ)]
    · simp [f]
    · intro n hn
      simp only [f]
      exact if_neg (by omega)
  have hH1_1 : H f 1 = 1 := by
    change (∑' n : ℕ, f (1 + n)) = 1
    rw [tsum_eq_single (0 : ℕ)]
    · simp [f]
    · intro n hn
      simp only [f]
      exact if_neg (by omega)
  have hH1_ge : ∀ s : ℕ, 2 ≤ s → H f s = 0 := by
    intro s hs
    change (∑' n : ℕ, f (s + n)) = 0
    rw [tsum_eq_sum (s := (∅ : Finset ℕ))]
    · exact Finset.sum_empty
    · intro n _
      simp only [f]
      exact if_neg (by omega)
  have hH2_0 : H (H f) 0 = 2 := by
    change (∑' n : ℕ, H f (0 + n)) = 2
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [zero_add, hH1_0, hH1_1]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      exact hH1_ge (0 + n) (by omega)
  have hH2_1 : H (H f) 1 = 1 := by
    change (∑' n : ℕ, H f (1 + n)) = 1
    rw [tsum_eq_single (0 : ℕ)]
    · exact hH1_1
    · intro n hn
      exact hH1_ge (1 + n) (by omega)
  have hH2_ge : ∀ s : ℕ, 2 ≤ s → H (H f) s = 0 := by
    intro s hs
    change (∑' n : ℕ, H f (s + n)) = 0
    rw [tsum_eq_sum (s := (∅ : Finset ℕ))]
    · exact Finset.sum_empty
    · intro n _
      exact hH1_ge (s + n) (by omega)
  have hH3_0 : H (H (H f)) 0 = 3 := by
    change (∑' n : ℕ, H (H f) (0 + n)) = 3
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [zero_add, hH2_0, hH2_1]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      exact hH2_ge (0 + n) (by omega)
  constructor
  · intro hA
    have h := hA f hfin 3 (by omega) 0
    have hR : (∑' n : ℕ, ((n + 1).choose (3 - 1) : ℝ) * f (0 + n)) = 1 := by
      rw [tsum_eq_single (1 : ℕ)]
      · have hc : (1 + 1).choose (3 - 1) = 1 := by decide
        rw [hc]
        simp [f]
      · intro n hn
        simp only [f]
        rw [if_neg (show 0 + n ≠ 1 by omega), mul_zero]
    have hL : H^[3] f 0 = 3 := hH3_0
    rw [hL, hR] at h
    norm_num at h
  · intro hB
    have h := hB f hfin
    have hL : (∑' n : ℕ, (n : ℝ) ^ 2 * f n) = 1 := by
      rw [tsum_eq_single (1 : ℕ)]
      · simp [f]
      · intro n hn
        simp only [f]
        rw [if_neg hn, mul_zero]
    have h3 : H^[3] f 0 = 3 := hH3_0
    have h2 : H^[2] f 0 = 2 := hH2_0
    rw [hL, h3, h2, hH1_0] at h
    norm_num at h

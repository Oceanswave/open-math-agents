import OMAStatements.S_arxiv_2304_08346
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2304.08346`: Curvature rigidity quartic inequality for minimal hypersurfaces

We treat the two regimes `n = 3` and `n ≥ 4` separately:

- For `n = 3`, `invariant k` is the negated sum of squared triple discriminants, which is
  manifestly nonpositive and vanishes if and only if `(k 0 - k 1)(k 1 - k 2)(k 2 - k 0) = 0`, i.e.,
  at least two of the three entries coincide.
- For `n ≥ 4`, if `∑ i, k i ^ 2 = 0` then all entries vanish. Otherwise we normalize to the compact
  unit trace-zero sphere `S = {y : Fin n → ℝ | ∑ i, y i = 0 ∧ ∑ i, y i ^ 2 = 1}`. On `S`, the
  quartic objective `F y = ∑ i, y i ^ 4` attains a global maximum. Using a three-variable
  mean-and-variance-preserving replacement `(a, b, c) ↦ (m - s, m - s, m + 2s)` (strictly
  increasing `F` whenever `a, b, c` are pairwise distinct and `a + b + c ≠ 0`, and preserving `F`
  while creating a nonzero-sum distinct triple with a fourth coordinate when `a + b + c = 0`),
  every global maximizer on `S` takes at most two distinct values. For a two-value vector in `S`
  with multiplicities `p, q ≥ 1` (`p + q = n`), exact algebra gives
  `p * q * n * (n - 1) * (F y - (n^2 - 3n + 3) / (n(n - 1))) = -n^2 * (p - 1) * (q - 1) ≤ 0`,
  with equality if and only if `p = 1` or `q = 1`.
-/

namespace OMA.Sub6B55_MinimalHypersurfaceRigidity

open OMA.S_arxiv_2304_08346

private def replace3 {n : ℕ} (k : Fin n → ℝ) (i₀ i₁ i₂ : Fin n) (u₀ u₁ u₂ : ℝ) : Fin n → ℝ :=
  fun j => if j = i₀ then u₀ else if j = i₁ then u₁ else if j = i₂ then u₂ else k j

private lemma sum_replace3 {n : ℕ} (k : Fin n → ℝ) {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (u₀ u₁ u₂ : ℝ) (g : ℝ → ℝ) :
    (∑ j : Fin n, g (replace3 k i₀ i₁ i₂ u₀ u₁ u₂ j)) - (∑ j : Fin n, g (k j)) =
      (g u₀ + g u₁ + g u₂) - (g (k i₀) + g (k i₁) + g (k i₂)) := by
  rw [← Finset.sum_sub_distrib]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ ({i₀, i₁, i₂} : Finset (Fin n)) →
      g (replace3 k i₀ i₁ i₂ u₀ u₁ u₂ j) - g (k j) = 0 := by
    intro j _ hj
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
    push Not at hj
    unfold replace3
    rw [if_neg hj.1, if_neg hj.2.1, if_neg hj.2.2, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁, i₂} : Finset (Fin n))) hzero]
  have hni0 : i₀ ∉ ({i₁, i₂} : Finset (Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨h01, h02⟩
  have hni1 : i₁ ∉ ({i₂} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    exact h12
  rw [Finset.sum_insert hni0, Finset.sum_insert hni1, Finset.sum_singleton]
  unfold replace3
  rw [if_pos rfl, if_neg h01.symm, if_pos rfl, if_neg h02.symm, if_neg h12.symm, if_pos rfl]
  ring

private lemma triple_collapse_nonzero (a b c : ℝ) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hsum_ne : a + b + c ≠ 0) :
    ∃ u v : ℝ, u + u + v = a + b + c ∧
      u ^ 2 + u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      a ^ 4 + b ^ 4 + c ^ 4 < u ^ 4 + u ^ 4 + v ^ 4 := by
  let m : ℝ := (a + b + c) / 3
  let x : ℝ := a - m
  let y : ℝ := b - m
  let z : ℝ := c - m
  have hxyz : x + y + z = 0 := by
    change (a - (a + b + c) / 3) + (b - (a + b + c) / 3) + (c - (a + b + c) / 3) = 0
    ring
  have hxy : x - y ≠ 0 := by
    intro h
    apply hab
    have h' : (a - (a + b + c) / 3) - (b - (a + b + c) / 3) = 0 := h
    linarith
  have hyz : y - z ≠ 0 := by
    intro h
    apply hbc
    have h' : (b - (a + b + c) / 3) - (c - (a + b + c) / 3) = 0 := h
    linarith
  have hzx : z - x ≠ 0 := by
    intro h
    apply hca
    have h' : (c - (a + b + c) / 3) - (a - (a + b + c) / 3) = 0 := h
    linarith
  have hd_pos : 0 < (x ^ 2 + y ^ 2 + z ^ 2) / 6 := by
    have hsq_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero hxy
    have hident : 2 * (x ^ 2 + y ^ 2 + z ^ 2) = (x - y) ^ 2 + (x + y) ^ 2 + 2 * z ^ 2 := by ring
    linarith [sq_nonneg (x + y), sq_nonneg z]
  let r : ℝ := Real.sqrt ((x ^ 2 + y ^ 2 + z ^ 2) / 6)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hr_sq : r ^ 2 = (x ^ 2 + y ^ 2 + z ^ 2) / 6 := Real.sq_sqrt hd_pos.le
  let s : ℝ := if 0 ≤ m then r else -r
  have hs_sq : s ^ 2 = (x ^ 2 + y ^ 2 + z ^ 2) / 6 := by
    by_cases hm : 0 ≤ m
    · change (if 0 ≤ m then r else -r) ^ 2 = _
      rw [if_pos hm]
      exact hr_sq
    · change (if 0 ≤ m then r else -r) ^ 2 = _
      rw [if_neg hm, neg_sq]
      exact hr_sq
  have hz_eq : z = -x - y := by linarith
  have hdisc : 27 * (4 * r ^ 6 - (x * y * z) ^ 2) = ((x - y) * (y - z) * (z - x)) ^ 2 := by
    have hr6 : r ^ 6 = (r ^ 2) ^ 3 := by ring
    rw [hr6, hr_sq, hz_eq]
    ring
  have hdisc_pos : 0 < 4 * r ^ 6 - (x * y * z) ^ 2 := by
    have hprod_ne : (x - y) * (y - z) * (z - x) ≠ 0 := mul_ne_zero (mul_ne_zero hxy hyz) hzx
    have hsq_pos : 0 < ((x - y) * (y - z) * (z - x)) ^ 2 := sq_pos_of_ne_zero hprod_ne
    linarith
  have hprod_pos : 0 < (2 * r ^ 3 - x * y * z) * (2 * r ^ 3 + x * y * z) := by
    have hfac : (2 * r ^ 3 - x * y * z) * (2 * r ^ 3 + x * y * z) =
        4 * r ^ 6 - (x * y * z) ^ 2 := by ring
    rw [hfac]
    exact hdisc_pos
  have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
  have hlt1 : x * y * z < 2 * r ^ 3 := by
    by_contra h
    push Not at h
    have h1 : 2 * r ^ 3 - x * y * z ≤ 0 := by linarith
    have h2 : 0 < 2 * r ^ 3 + x * y * z := by linarith
    have hnp : (2 * r ^ 3 - x * y * z) * (2 * r ^ 3 + x * y * z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2.le
    linarith
  have hlt2 : -2 * r ^ 3 < x * y * z := by
    by_contra h
    push Not at h
    have h1 : 2 * r ^ 3 + x * y * z ≤ 0 := by linarith
    have h2 : 0 < 2 * r ^ 3 - x * y * z := by linarith
    have hnp : (2 * r ^ 3 - x * y * z) * (2 * r ^ 3 + x * y * z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2.le h1
    linarith
  have ha : a = m + x := by
    change a = (a + b + c) / 3 + (a - (a + b + c) / 3)
    ring
  have hb : b = m + y := by
    change b = (a + b + c) / 3 + (b - (a + b + c) / 3)
    ring
  have hc : c = m + z := by
    change c = (a + b + c) / 3 + (c - (a + b + c) / 3)
    ring
  refine ⟨m - s, m + 2 * s, ?_, ?_, ?_⟩
  · have hm3 : 3 * m = a + b + c := by
      change 3 * ((a + b + c) / 3) = a + b + c
      ring
    linarith
  · have h1 : (m - s) ^ 2 + (m - s) ^ 2 + (m + 2 * s) ^ 2 = 3 * m ^ 2 + 6 * s ^ 2 := by ring
    have h2 : a ^ 2 + b ^ 2 + c ^ 2 =
        3 * m ^ 2 + 2 * m * (x + y + z) + (x ^ 2 + y ^ 2 + z ^ 2) := by
      rw [ha, hb, hc]
      ring
    rw [h1, h2, hxyz, hs_sq]
    ring
  · have hs4 : s ^ 4 = ((x ^ 2 + y ^ 2 + z ^ 2) / 6) ^ 2 := by
      have hs4' : s ^ 4 = (s ^ 2) ^ 2 := by ring
      rw [hs4', hs_sq]
    have hdiff : ((m - s) ^ 4 + (m - s) ^ 4 + (m + 2 * s) ^ 4) -
        (a ^ 4 + b ^ 4 + c ^ 4) = 12 * m * (2 * s ^ 3 - x * y * z) := by
      rw [ha, hb, hc]
      have hstep : ((m - s) ^ 4 + (m - s) ^ 4 + (m + 2 * s) ^ 4) -
          ((m + x) ^ 4 + (m + y) ^ 4 + (m + z) ^ 4) =
          36 * m ^ 2 * s ^ 2 + 24 * m * s ^ 3 + 18 * s ^ 4 -
          (4 * m ^ 3 * (x + y + z) + 6 * m ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) +
            4 * m * (x ^ 3 + y ^ 3 + z ^ 3) + (x ^ 4 + y ^ 4 + z ^ 4)) := by ring
      rw [hstep, hs_sq, hs4, hz_eq]
      ring
    have hm_ne : m ≠ 0 := by
      intro h0
      apply hsum_ne
      have h0' : (a + b + c) / 3 = 0 := h0
      linarith
    have hpos_diff : 0 < 12 * m * (2 * s ^ 3 - x * y * z) := by
      by_cases hm : 0 ≤ m
      · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm_ne)
        have hs_eq : s = r := if_pos hm
        rw [hs_eq]
        exact mul_pos (by linarith) (by linarith)
      · have hm_neg : m < 0 := not_le.mp hm
        have hs_eq : s = -r := if_neg hm
        rw [hs_eq]
        have hneg3 : (-r) ^ 3 = -(r ^ 3) := by ring
        rw [hneg3]
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith

private lemma triple_collapse_zero (a b c d : ℝ) (hab : a ≠ b) (hsum : a + b + c = 0) :
    ∃ u v : ℝ, u + u + v = a + b + c ∧
      u ^ 2 + u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      u ^ 4 + u ^ 4 + v ^ 4 = a ^ 4 + b ^ 4 + c ^ 4 ∧
      u ≠ v ∧ v ≠ d ∧ d ≠ u ∧ u + v + d ≠ 0 := by
  have hd_pos : 0 < (a ^ 2 + b ^ 2 + c ^ 2) / 6 := by
    have hsq_pos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    have hident : 2 * (a ^ 2 + b ^ 2 + c ^ 2) = (a - b) ^ 2 + (a + b) ^ 2 + 2 * c ^ 2 := by ring
    linarith [sq_nonneg (a + b), sq_nonneg c]
  let r : ℝ := Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 6)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hr_sq : r ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) / 6 := Real.sq_sqrt hd_pos.le
  have hc_eq : c = -a - b := by linarith
  have hcheck : ∀ s : ℝ, s ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) / 6 →
      (-s) + (-s) + (2 * s) = a + b + c ∧
      (-s) ^ 2 + (-s) ^ 2 + (2 * s) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      (-s) ^ 4 + (-s) ^ 4 + (2 * s) ^ 4 = a ^ 4 + b ^ 4 + c ^ 4 := by
    intro s hs
    refine ⟨by linarith, ?_, ?_⟩
    · have hsq : (-s) ^ 2 + (-s) ^ 2 + (2 * s) ^ 2 = 6 * s ^ 2 := by ring
      rw [hsq, hs]
      ring
    · have hpow : (-s) ^ 4 + (-s) ^ 4 + (2 * s) ^ 4 = 18 * (s ^ 2) ^ 2 := by ring
      rw [hpow, hs, hc_eq]
      ring
  by_cases hd1 : d ≠ -r ∧ d ≠ 2 * r
  · rcases hcheck r hr_sq with ⟨h1, h2, h4⟩
    refine ⟨-r, 2 * r, h1, h2, h4, by linarith, hd1.2.symm, hd1.1, ?_⟩
    intro h0
    exact hd1.1 (by linarith)
  · rcases hcheck (-r) (by rw [neg_sq]; exact hr_sq) with ⟨h1, h2, h4⟩
    have hd2 : d ≠ r ∧ d ≠ -2 * r := by
      rw [not_and_or, not_not, not_not] at hd1
      rcases hd1 with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    refine ⟨r, -2 * r, ?_, ?_, ?_, by linarith, hd2.2.symm, hd2.1, ?_⟩
    · rw [← h1]
      ring
    · rw [← h2]
      ring
    · rw [← h4]
      ring
    · intro h0
      exact hd2.1 (by linarith)

private def unitSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {k | ∑ i, k i = 0 ∧ ∑ i, k i ^ 2 = 1}

private lemma exists_better_of_distinct_nonzero {n : ℕ} {k : Fin n → ℝ} (hk : k ∈ unitSphere n)
    {i₀ i₁ i₂ : Fin n} (h01 : k i₀ ≠ k i₁) (h12 : k i₁ ≠ k i₂) (h20 : k i₂ ≠ k i₀)
    (hsum_ne : k i₀ + k i₁ + k i₂ ≠ 0) :
    ∃ k' ∈ unitSphere n, (∑ i, k i ^ 4) < ∑ i, k' i ^ 4 := by
  have hi01 : i₀ ≠ i₁ := fun h => h01 (congrArg k h)
  have hi02 : i₀ ≠ i₂ := fun h => h20 (congrArg k h.symm)
  have hi12 : i₁ ≠ i₂ := fun h => h12 (congrArg k h)
  obtain ⟨u, v, h1, h2, h4⟩ := triple_collapse_nonzero (k i₀) (k i₁) (k i₂) h01 h12 h20 hsum_ne
  let k' := replace3 k i₀ i₁ i₂ u u v
  have hs1 : (∑ j : Fin n, k' j) - (∑ j : Fin n, k j) = (u + u + v) - (k i₀ + k i₁ + k i₂) :=
    sum_replace3 k hi01 hi02 hi12 u u v (fun t => t)
  have hs2 : (∑ j : Fin n, k' j ^ 2) - (∑ j : Fin n, k j ^ 2) =
      (u ^ 2 + u ^ 2 + v ^ 2) - (k i₀ ^ 2 + k i₁ ^ 2 + k i₂ ^ 2) :=
    sum_replace3 k hi01 hi02 hi12 u u v (fun t => t ^ 2)
  have hs4 : (∑ j : Fin n, k' j ^ 4) - (∑ j : Fin n, k j ^ 4) =
      (u ^ 4 + u ^ 4 + v ^ 4) - (k i₀ ^ 4 + k i₁ ^ 4 + k i₂ ^ 4) :=
    sum_replace3 k hi01 hi02 hi12 u u v (fun t => t ^ 4)
  have hk1 : ∑ j : Fin n, k j = 0 := hk.1
  have hk2 : ∑ j : Fin n, k j ^ 2 = 1 := hk.2
  exact ⟨k', ⟨by linarith, by linarith⟩, by linarith⟩

private lemma max_at_most_two_values {n : ℕ} (hn : 4 ≤ n) {k : Fin n → ℝ}
    (hk : k ∈ unitSphere n) (hmax : IsMaxOn (fun y : Fin n → ℝ => ∑ i, y i ^ 4) (unitSphere n) k) :
    ¬ ∃ i₀ i₁ i₂ : Fin n, k i₀ ≠ k i₁ ∧ k i₁ ≠ k i₂ ∧ k i₂ ≠ k i₀ := by
  rintro ⟨i₀, i₁, i₂, h01, h12, h20⟩
  by_cases hsum : k i₀ + k i₁ + k i₂ = 0
  · have hcard3 : ({i₀, i₁, i₂} : Finset (Fin n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (by rw [Finset.card_singleton]) 1)) 1)
    have hlt : ({i₀, i₁, i₂} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₃, _, hi₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi₃_not
    push Not at hi₃_not
    have hi01 : i₀ ≠ i₁ := fun h => h01 (congrArg k h)
    have hi02 : i₀ ≠ i₂ := fun h => h20 (congrArg k h.symm)
    have hi12 : i₁ ≠ i₂ := fun h => h12 (congrArg k h)
    obtain ⟨u, v, h1, h2, h4, huv, hvd, hdu, hne0⟩ :=
      triple_collapse_zero (k i₀) (k i₁) (k i₂) (k i₃) h01 hsum
    let k' := replace3 k i₀ i₁ i₂ u u v
    have hs1 : (∑ j : Fin n, k' j) - (∑ j : Fin n, k j) = (u + u + v) - (k i₀ + k i₁ + k i₂) :=
      sum_replace3 k hi01 hi02 hi12 u u v (fun t => t)
    have hs2 : (∑ j : Fin n, k' j ^ 2) - (∑ j : Fin n, k j ^ 2) =
        (u ^ 2 + u ^ 2 + v ^ 2) - (k i₀ ^ 2 + k i₁ ^ 2 + k i₂ ^ 2) :=
      sum_replace3 k hi01 hi02 hi12 u u v (fun t => t ^ 2)
    have hs4 : (∑ j : Fin n, k' j ^ 4) - (∑ j : Fin n, k j ^ 4) =
        (u ^ 4 + u ^ 4 + v ^ 4) - (k i₀ ^ 4 + k i₁ ^ 4 + k i₂ ^ 4) :=
      sum_replace3 k hi01 hi02 hi12 u u v (fun t => t ^ 4)
    have hk1 : ∑ j : Fin n, k j = 0 := hk.1
    have hk2 : ∑ j : Fin n, k j ^ 2 = 1 := hk.2
    have hk'_mem : k' ∈ unitSphere n := ⟨by linarith, by linarith⟩
    have hk'_F : (∑ j : Fin n, k' j ^ 4) = ∑ j : Fin n, k j ^ 4 := by linarith
    have hk'0 : k' i₀ = u := by
      unfold k' replace3
      rw [if_pos rfl]
    have hk'2 : k' i₂ = v := by
      unfold k' replace3
      rw [if_neg hi02.symm, if_neg hi12.symm, if_pos rfl]
    have hk'3 : k' i₃ = k i₃ := by
      unfold k' replace3
      rw [if_neg hi₃_not.1, if_neg hi₃_not.2.1, if_neg hi₃_not.2.2]
    obtain ⟨k'', hk''_mem, hk''_gt⟩ :=
      exists_better_of_distinct_nonzero (i₀ := i₀) (i₁ := i₂) (i₂ := i₃) hk'_mem
        (by rw [hk'0, hk'2]; exact huv)
        (by rw [hk'2, hk'3]; exact hvd)
        (by rw [hk'3, hk'0]; exact hdu)
        (by rw [hk'0, hk'2, hk'3]; exact hne0)
    have hle : (∑ j : Fin n, k'' j ^ 4) ≤ ∑ j : Fin n, k j ^ 4 := hmax hk''_mem
    linarith
  · obtain ⟨k', hk'_mem, hk'_gt⟩ := exists_better_of_distinct_nonzero hk h01 h12 h20 hsum
    have hle : (∑ j : Fin n, k' j ^ 4) ≤ ∑ j : Fin n, k j ^ 4 := hmax hk'_mem
    linarith

private lemma two_values_bound {n : ℕ} (hn : 4 ≤ n) {k : Fin n → ℝ}
    (hk : k ∈ unitSphere n)
    (htwo : ¬ ∃ i₀ i₁ i₂ : Fin n, k i₀ ≠ k i₁ ∧ k i₁ ≠ k i₂ ∧ k i₂ ≠ k i₀) :
    (∑ i, k i ^ 4) ≤ ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) ∧
    ((∑ i, k i ^ 4) = ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) →
      ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let u : ℝ := k i₀
  have hex : ∃ i₁ : Fin n, k i₁ ≠ u := by
    by_contra hall
    push Not at hall
    have hsum0 : (n : ℝ) * u = 0 := by
      calc (n : ℝ) * u
          = ∑ _j : Fin n, u := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ j : Fin n, k j := Finset.sum_congr rfl fun j _ => (hall j).symm
        _ = 0 := hk.1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu0 : u = 0 := (mul_eq_zero.mp hsum0).resolve_left hn_ne
    have hsq0 : (∑ j : Fin n, k j ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hall j, hu0]
      ring
    linarith [hk.2]
  obtain ⟨i₁, hi₁⟩ := hex
  let v : ℝ := k i₁
  have hval : ∀ j : Fin n, k j = u ∨ k j = v := by
    intro j
    by_contra hnot
    rw [not_or] at hnot
    exact htwo ⟨i₀, i₁, j, hi₁.symm, Ne.symm hnot.2, hnot.1⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun j => k j = u)
  let B : Finset (Fin n) := Finset.univ.filter (fun j => ¬ k j = u)
  have hAB : A.card + B.card = n := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun j => k j = u) (fun _ => (1 : ℕ))
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, mul_one, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hA_pos : 1 ≤ A.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hB_pos : 1 ≤ B.card :=
    Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
  have hsum_fn : ∀ g : ℝ → ℝ, (∑ j : Fin n, g (k j)) = (A.card : ℝ) * g u + (B.card : ℝ) * g v := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => k j = u) (fun j => g (k j))]
    have hA_sum : ∑ j ∈ A, g (k j) = (A.card : ℝ) * g u := by
      calc ∑ j ∈ A, g (k j)
          = ∑ _j ∈ A, g u := Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ = (A.card : ℝ) * g u := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB_sum : ∑ j ∈ B, g (k j) = (B.card : ℝ) * g v := by
      calc ∑ j ∈ B, g (k j)
          = ∑ _j ∈ B, g v := Finset.sum_congr rfl fun j hj => by
            have hjne : k j ≠ u := (Finset.mem_filter.mp hj).2
            rw [(hval j).resolve_left hjne]
        _ = (B.card : ℝ) * g v := by rw [Finset.sum_const, nsmul_eq_mul]
    exact congrArg₂ (· + ·) hA_sum hB_sum
  let p : ℝ := (A.card : ℝ)
  let q : ℝ := (B.card : ℝ)
  have hp1 : 1 ≤ p := Nat.one_le_cast.mpr hA_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr hB_pos
  have hpq_sum : p + q = (n : ℝ) := by
    change (A.card : ℝ) + (B.card : ℝ) = (n : ℝ)
    rw [← Nat.cast_add, hAB]
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : p * u + q * v = 0 := by
    have h := hsum_fn (fun t => t)
    change (∑ j : Fin n, k j) = p * u + q * v at h
    rw [hk.1] at h
    exact h.symm
  have hs2 : p * u ^ 2 + q * v ^ 2 = 1 := by
    have h := hsum_fn (fun t => t ^ 2)
    change (∑ j : Fin n, k j ^ 2) = p * u ^ 2 + q * v ^ 2 at h
    rw [hk.2] at h
    exact h.symm
  have hs4 : (∑ j : Fin n, k j ^ 4) = p * u ^ 4 + q * v ^ 4 := hsum_fn (fun t => t ^ 4)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq_pos.ne'
  have hqv : q * v = -(p * u) := by linarith
  have hid_mul : q ^ 3 * (p * q * (p + q) * (p * u ^ 4 + q * v ^ 4)) =
      q ^ 3 * (((p + q) ^ 2 - 3 * p * q) * (p * u ^ 2 + q * v ^ 2) ^ 2) := by
    have hL : q ^ 3 * (p * q * (p + q) * (p * u ^ 4 + q * v ^ 4)) =
        p * q * (p + q) * (p * q ^ 3 * u ^ 4 + (q * v) ^ 4) := by ring
    have hR : q ^ 3 * (((p + q) ^ 2 - 3 * p * q) * (p * u ^ 2 + q * v ^ 2) ^ 2) =
        q * ((p + q) ^ 2 - 3 * p * q) * (p * q * u ^ 2 + (q * v) ^ 2) ^ 2 := by ring
    rw [hL, hR, hqv]
    ring
  have hid : p * q * (p + q) * (p * u ^ 4 + q * v ^ 4) =
      ((p + q) ^ 2 - 3 * p * q) * (p * u ^ 2 + q * v ^ 2) ^ 2 :=
    mul_left_cancel₀ hq3_ne hid_mul
  rw [hpq_sum, hs2, one_pow, mul_one, ← hs4] at hid
  have hden_pos : 0 < p * q * (n : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos hp_pos hq_pos) hn_pos) hn1_pos
  have hkey : p * q * (n : ℝ) * ((n : ℝ) - 1) *
      ((∑ j : Fin n, k j ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) =
      -((n : ℝ) ^ 2 * ((p - 1) * (q - 1))) := by
    calc p * q * (n : ℝ) * ((n : ℝ) - 1) *
          ((∑ j : Fin n, k j ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)))
        = ((n : ℝ) - 1) * (p * q * (n : ℝ) * (∑ j : Fin n, k j ^ 4)) -
            p * q * (((n : ℝ) * ((n : ℝ) - 1)) *
              (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * ((n : ℝ) - 1)))) := by ring
      _ = ((n : ℝ) - 1) * (p * q * (n : ℝ) * (∑ j : Fin n, k j ^ 4)) -
            p * q * ((n : ℝ) ^ 2 - 3 * n + 3) := by
          rw [mul_div_cancel₀ _ (mul_ne_zero hn_pos.ne' hn1_pos.ne')]
      _ = ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 3 * p * q) -
            p * q * ((n : ℝ) ^ 2 - 3 * n + 3) := by
          rw [hid]
      _ = -((n : ℝ) ^ 2 * ((p - 1) * (q - 1))) := by
          rw [← hpq_sum]
          ring
  constructor
  · have hnonpos : p * q * (n : ℝ) * ((n : ℝ) - 1) *
        ((∑ j : Fin n, k j ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) ≤ 0 := by
      rw [hkey]
      have hnn : 0 ≤ (n : ℝ) ^ 2 * ((p - 1) * (q - 1)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      linarith
    have hdiff_le : (∑ j : Fin n, k j ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) ≤ 0 :=
      nonpos_of_mul_nonpos_right hnonpos hden_pos
    linarith
  · intro heq
    rw [heq, sub_self, mul_zero] at hkey
    have hprod0 : (p - 1) * (q - 1) = 0 := by
      have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
      have h0 : (n : ℝ) ^ 2 * ((p - 1) * (q - 1)) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hn2_ne
    rcases mul_eq_zero.mp hprod0 with hp_eq | hq_eq
    · have hA1 : A.card = 1 := by
        have hp1' : (A.card : ℝ) = ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one]
          change p = 1
          linarith
        exact Nat.cast_injective hp1'
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hA1
      refine ⟨i, v, fun j hj => ?_⟩
      have hj_not : j ∉ A := by
        rw [hi, Finset.mem_singleton]
        exact hj
      have hjne : k j ≠ u := fun hku => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hku⟩)
      exact (hval j).resolve_left hjne
    · have hB1 : B.card = 1 := by
        have hq1' : (B.card : ℝ) = ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one]
          change q = 1
          linarith
        exact Nat.cast_injective hq1'
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hB1
      refine ⟨i, u, fun j hj => ?_⟩
      have hj_not : j ∉ B := by
        rw [hi, Finset.mem_singleton]
        exact hj
      by_contra hjne
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)

private lemma sphere_max_bound {n : ℕ} (hn : 4 ≤ n) :
    ∀ k ∈ unitSphere n, (∑ i, k i ^ 4) ≤ ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) := by
  have hclosed : IsClosed (unitSphere n) := by
    have hc1 : IsClosed {k : Fin n → ℝ | ∑ i, k i = 0} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    have hc2 : IsClosed {k : Fin n → ℝ | ∑ i, k i ^ 2 = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
        continuous_const
    exact hc1.inter hc2
  have hsub : unitSphere n ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
    intro k hk i _
    have hle : k i ^ 2 ≤ 1 := by
      calc k i ^ 2 ≤ ∑ j : Fin n, k j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
        _ = 1 := hk.2
    have hlow : -1 ≤ k i := by
      have hsq : 0 ≤ (k i + 1) ^ 2 := sq_nonneg (k i + 1)
      have hexp : (k i + 1) ^ 2 = k i ^ 2 + 2 * k i + 1 := by ring
      linarith
    have hhigh : k i ≤ 1 := by
      have hsq : 0 ≤ (k i - 1) ^ 2 := sq_nonneg (k i - 1)
      have hexp : (k i - 1) ^ 2 = k i ^ 2 - 2 * k i + 1 := by ring
      linarith
    exact ⟨hlow, hhigh⟩
  have hcomp : IsCompact (unitSphere n) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : (unitSphere n).Nonempty := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by
      intro h
      have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 at hv
      omega
    let k₀ : Fin n → ℝ :=
      fun i => if i = i₀ then 1 / Real.sqrt 2 else if i = i₁ then -1 / Real.sqrt 2 else 0
    have hsum_k₀ : ∀ g : ℝ → ℝ, g 0 = 0 →
        ∑ i : Fin n, g (k₀ i) = g (1 / Real.sqrt 2) + g (-1 / Real.sqrt 2) := by
      intro g hg0
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ ({i₀, i₁} : Finset (Fin n)) →
          g (k₀ i) = 0 := by
        intro i _ hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        push Not at hi
        change g (if i = i₀ then _ else if i = i₁ then _ else 0) = 0
        rw [if_neg hi.1, if_neg hi.2, hg0]
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n))) hzero]
      have hni0 : i₀ ∉ ({i₁} : Finset (Fin n)) := by
        rw [Finset.mem_singleton]
        exact hi01
      rw [Finset.sum_insert hni0, Finset.sum_singleton]
      change g (if i₀ = i₀ then _ else _) + g (if i₁ = i₀ then _ else if i₁ = i₁ then _ else _) = _
      rw [if_pos rfl, if_neg hi01.symm, if_pos rfl]
    refine ⟨k₀, ?_, ?_⟩
    · have h : ∑ i : Fin n, k₀ i = 1 / Real.sqrt 2 + -1 / Real.sqrt 2 := hsum_k₀ (fun t => t) rfl
      rw [h]
      ring
    · have h : ∑ i : Fin n, k₀ i ^ 2 = (1 / Real.sqrt 2) ^ 2 + (-1 / Real.sqrt 2) ^ 2 :=
        hsum_k₀ (fun t => t ^ 2) (by ring)
      rw [h, div_pow, div_pow, one_pow, neg_sq, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
  have hF_cont : Continuous (fun k : Fin n → ℝ => ∑ i, k i ^ 4) :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 4
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := hcomp.exists_isMaxOn hne hF_cont.continuousOn
  have htwo := max_at_most_two_values hn hkstar_mem hkstar_max
  have hstar_le := (two_values_bound hn hkstar_mem htwo).1
  intro k hk
  exact le_trans (hkstar_max hk) hstar_le

private lemma invariant_eq_zero_of_const_off_one {n : ℕ} (hn : 4 ≤ n) (k : Fin n → ℝ)
    (hsum : ∑ i, k i = 0) (i : Fin n) (c : ℝ) (hc : ∀ j : Fin n, j ≠ i → k j = c) :
    (∑ j, k j ^ 4) - (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ j, k j ^ 2) ^ 2 =
      0 := by
  have hsum_fn : ∀ g : ℝ → ℝ, (∑ j : Fin n, g (k j)) = g (k i) + ((n : ℝ) - 1) * g c := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ (fun j => g (k j)) (Finset.mem_univ i)]
    congr 1
    calc ∑ j ∈ Finset.univ.erase i, g (k j)
        = ∑ _j ∈ Finset.univ.erase i, g c :=
          Finset.sum_congr rfl fun j hj => by rw [hc j (Finset.mem_erase.mp hj).1]
      _ = ((Finset.univ.erase i).card : ℝ) * g c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - 1) * g c := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hki : k i = -(((n : ℝ) - 1) * c) := by
    have h : ∑ j : Fin n, k j = k i + ((n : ℝ) - 1) * c := hsum_fn (fun t => t)
    rw [hsum] at h
    linarith
  have hs2 : (∑ j : Fin n, k j ^ 2) = (k i) ^ 2 + ((n : ℝ) - 1) * c ^ 2 := hsum_fn (fun t => t ^ 2)
  have hs4 : (∑ j : Fin n, k j ^ 4) = (k i) ^ 4 + ((n : ℝ) - 1) * c ^ 4 := hsum_fn (fun t => t ^ 4)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hmul : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn_ne hn1_ne
  apply mul_left_cancel₀ hmul
  rw [mul_zero, mul_sub]
  have hterm : (n : ℝ) * ((n : ℝ) - 1) *
      ((((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ j, k j ^ 2) ^ 2) =
      ((n : ℝ) ^ 2 - 3 * n + 3) * (∑ j, k j ^ 2) ^ 2 := by
    rw [← mul_assoc, mul_div_cancel₀ _ hmul]
  rw [hterm, hs4, hs2, hki]
  ring

private lemma case_three (k : Fin 3 → ℝ) :
    invariant k ≤ 0 ∧ (invariant k = 0 ↔
      ∃ i : Fin 3, ∃ c : ℝ, ∀ j : Fin 3, j ≠ i → k j = c) := by
  unfold invariant
  rw [if_pos rfl]
  let term : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a b d => (k a - k b) ^ 2 * (k b - k d) ^ 2 * (k d - k a) ^ 2
  have hterm_nn : ∀ a b d : Fin 3, 0 ≤ term a b d := fun a b d =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, term a b d :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun d _ => hterm_nn a b d
  refine ⟨neg_nonpos.mpr hsum_nn, ?_⟩
  constructor
  · intro hneg0
    have hsum0 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, term a b d = 0 := neg_eq_zero.mp hneg0
    have h0 : ∑ b : Fin 3, ∑ d : Fin 3, term 0 b d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun d _ => hterm_nn a b d).mp hsum0 0 (Finset.mem_univ 0)
    have h01 : ∑ d : Fin 3, term 0 1 d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        Finset.sum_nonneg fun d _ => hterm_nn 0 b d).mp h0 1 (Finset.mem_univ 1)
    have h012 : term 0 1 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hterm_nn 0 1 d).mp h01 2 (Finset.mem_univ 2)
    rcases mul_eq_zero.mp h012 with h12 | h20
    · rcases mul_eq_zero.mp h12 with h01' | h12'
      · have hkeq : k 0 = k 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h01')
        refine ⟨2, k 0, fun j hj => ?_⟩
        have hjlt := j.isLt
        have hjne : j.val ≠ 2 := fun hv => hj (Fin.ext hv)
        have hcases : j.val = 0 ∨ j.val = 1 := by omega
        rcases hcases with hv | hv
        · rw [show j = 0 from Fin.ext hv]
        · rw [show j = 1 from Fin.ext hv, hkeq]
      · have hkeq : k 1 = k 2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h12')
        refine ⟨0, k 1, fun j hj => ?_⟩
        have hjlt := j.isLt
        have hjne : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
        have hcases : j.val = 1 ∨ j.val = 2 := by omega
        rcases hcases with hv | hv
        · rw [show j = 1 from Fin.ext hv]
        · rw [show j = 2 from Fin.ext hv, hkeq]
    · have hkeq : k 2 = k 0 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h20)
      refine ⟨1, k 2, fun j hj => ?_⟩
      have hjlt := j.isLt
      have hjne : j.val ≠ 1 := fun hv => hj (Fin.ext hv)
      have hcases : j.val = 0 ∨ j.val = 2 := by omega
      rcases hcases with hv | hv
      · rw [show j = 0 from Fin.ext hv, hkeq]
      · rw [show j = 2 from Fin.ext hv]
  · rintro ⟨i, c, hc⟩
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun d _ => ?_
    by_cases hab : a = b
    · rw [hab, sub_self]
      ring
    · by_cases hbd : b = d
      · rw [hbd, sub_self]
        ring
      · by_cases hda : d = a
        · rw [hda, sub_self]
          ring
        · by_cases hai : a = i
          · rw [hc b (fun h => hab (hai.trans h.symm)),
              hc d (fun h => hda (h.trans hai.symm)), sub_self]
            ring
          · by_cases hbi : b = i
            · rw [hc d (fun h => hbd (hbi.trans h.symm)), hc a hai, sub_self]
              ring
            · rw [hc a hai, hc b hbi, sub_self]
              ring

private lemma main_proof : ∀ (n : ℕ) (_ : 3 ≤ n) (k : Fin n → ℝ), (∑ i, k i = 0) →
    invariant k ≤ 0 ∧ (invariant k = 0 ↔
      ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  intro n hn k hsum
  by_cases hn3 : n = 3
  · subst hn3
    exact case_three k
  · have hn4 : 4 ≤ n := by omega
    unfold invariant
    rw [if_neg hn3]
    by_cases hS2 : ∑ i, k i ^ 2 = 0
    · have hk0 : ∀ j : Fin n, k j = 0 := fun j =>
        eq_zero_of_pow_eq_zero
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (k i)).mp hS2 j
            (Finset.mem_univ j))
      have hS4 : ∑ i, k i ^ 4 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hk0 j]
        ring
      rw [hS4, hS2]
      have h0 : (0 : ℝ) - (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * 0 ^ 2 = 0 := by ring
      rw [h0]
      exact ⟨le_rfl, ⟨fun _ => ⟨⟨0, by omega⟩, 0, fun j _ => hk0 j⟩, fun _ => rfl⟩⟩
    · have hS2_nn : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (k i)
      have hS2_pos : 0 < ∑ i, k i ^ 2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2)
      let r : ℝ := Real.sqrt (∑ i, k i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hS2_pos
      have hr_sq : r ^ 2 = ∑ i, k i ^ 2 := Real.sq_sqrt hS2_pos.le
      let k₀ : Fin n → ℝ := fun i => k i / r
      have hk₀_mem : k₀ ∈ unitSphere n := by
        refine ⟨?_, ?_⟩
        · calc ∑ i : Fin n, k i / r
              = (∑ i : Fin n, k i) / r := (Finset.sum_div Finset.univ k r).symm
            _ = 0 := by rw [hsum, zero_div]
        · calc ∑ i : Fin n, (k i / r) ^ 2
              = ∑ i : Fin n, k i ^ 2 / r ^ 2 :=
                Finset.sum_congr rfl fun i _ => div_pow (k i) r 2
            _ = (∑ i : Fin n, k i ^ 2) / r ^ 2 :=
                (Finset.sum_div Finset.univ (fun i => k i ^ 2) (r ^ 2)).symm
            _ = 1 := by rw [hr_sq, div_self hS2_pos.ne']
      have hS4_scale : (∑ i : Fin n, k i ^ 4) =
          (∑ i : Fin n, k i ^ 2) ^ 2 * (∑ i : Fin n, k₀ i ^ 4) := by
        have hdiv : (∑ i : Fin n, k₀ i ^ 4) =
            (∑ i : Fin n, k i ^ 4) / (∑ i : Fin n, k i ^ 2) ^ 2 := by
          calc ∑ i : Fin n, (k i / r) ^ 4
              = ∑ i : Fin n, k i ^ 4 / r ^ 4 :=
                Finset.sum_congr rfl fun i _ => div_pow (k i) r 4
            _ = (∑ i : Fin n, k i ^ 4) / r ^ 4 :=
                (Finset.sum_div Finset.univ (fun i => k i ^ 4) (r ^ 4)).symm
            _ = (∑ i : Fin n, k i ^ 4) / (∑ i : Fin n, k i ^ 2) ^ 2 := by
                have hr4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
                rw [hr4, hr_sq]
        rw [hdiv, mul_div_cancel₀ _ (pow_ne_zero 2 hS2_pos.ne')]
      have hbound : (∑ i : Fin n, k₀ i ^ 4) ≤ ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) :=
        sphere_max_bound hn4 k₀ hk₀_mem
      have hinv_eq : (∑ i, k i ^ 4) -
          (((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 2 =
          (∑ i, k i ^ 2) ^ 2 *
            ((∑ i, k₀ i ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) := by
        rw [hS4_scale]
        ring
      have hS2_sq_pos : 0 < (∑ i, k i ^ 2) ^ 2 := pow_pos hS2_pos 2
      constructor
      · rw [hinv_eq]
        exact mul_nonpos_of_nonneg_of_nonpos hS2_sq_pos.le (sub_nonpos.mpr hbound)
      · constructor
        · intro hzero
          rw [hinv_eq] at hzero
          have hsub0 : (∑ i, k₀ i ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) = 0 :=
            (mul_eq_zero.mp hzero).resolve_left hS2_sq_pos.ne'
          have hk₀_eq : (∑ i, k₀ i ^ 4) = ((n : ℝ) ^ 2 - 3 * n + 3) / ((n : ℝ) * (n - 1)) :=
            sub_eq_zero.mp hsub0
          have hk₀_max : IsMaxOn (fun y : Fin n → ℝ => ∑ i, y i ^ 4) (unitSphere n) k₀ := by
            intro y hy
            change (∑ i, y i ^ 4) ≤ (∑ i, k₀ i ^ 4)
            rw [hk₀_eq]
            exact sphere_max_bound hn4 y hy
          have htwo := max_at_most_two_values hn4 hk₀_mem hk₀_max
          obtain ⟨i, c, hc⟩ := (two_values_bound hn4 hk₀_mem htwo).2 hk₀_eq
          refine ⟨i, c * r, fun j hj => ?_⟩
          have hdiv_eq : k j / r = c := hc j hj
          exact (div_eq_iff hr_pos.ne').mp hdiv_eq
        · rintro ⟨i, c, hc⟩
          exact invariant_eq_zero_of_const_off_one hn4 k hsum i c hc

end OMA.Sub6B55_MinimalHypersurfaceRigidity

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main :=
  OMA.Sub6B55_MinimalHypersurfaceRigidity.main_proof

import OMAStatements.S_arxiv_2012_02617
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2012.02617`: Truncating majorization constraints for bounded row sums

Since every row sum satisfies `r i ≤ b`, every column index `j : Fin n` with `b ≤ j.val` has
`conjugate r j = 0`. Consequently, for every `k > b`, the `k`-prefix sum of `conjugate r` already
equals the full sum `∑ j, conjugate r j = ∑ j, c j`, which bounds `prefixSum c k` from above
because `c` takes values in `ℕ`. Thus verifying the prefix inequalities for `k ≤ b` is equivalent
to verifying them for all `k ≤ n`.
-/

namespace OMA.Sub6B55_OnnMajorization

open OMA.S_arxiv_2012_02617

private lemma conjugate_eq_zero_of_le {m n b : ℕ} {r : Fin m → ℕ}
    (hr : ∀ i, r i ≤ b) {j : Fin n} (hj : b ≤ j.val) :
    conjugate r j = 0 := by
  unfold conjugate
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hi := hr i
  omega

private lemma main_proof : ∀ (m n b : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ),
    0 < m → 0 < n → (∀ i, r i ≤ n) → (∀ i, r i ≤ b) → Antitone c →
    (∑ j, c j) = ∑ j : Fin n, conjugate r j →
    ((∀ k ≤ n, prefixSum c k ≤ prefixSum (conjugate (n := n) r) k) ↔
     (∀ k ≤ n, k ≤ b → prefixSum c k ≤ prefixSum (conjugate (n := n) r) k)) := by
  intro m n b r c _ _ _ hrb _ hsum
  refine ⟨fun h k hk _ => h k hk, fun h k hk => ?_⟩
  by_cases hkb : k ≤ b
  · exact h k hk hkb
  · have hpref : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
      unfold prefixSum
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      rw [Finset.mem_filter] at hj
      refine conjugate_eq_zero_of_le hrb ?_
      have hjk : ¬ j.val < k := fun hlt => hj ⟨Finset.mem_univ j, hlt⟩
      omega
    rw [hpref, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

end OMA.Sub6B55_OnnMajorization

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main :=
  OMA.Sub6B55_OnnMajorization.main_proof

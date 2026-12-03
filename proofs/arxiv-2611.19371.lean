import OMAStatements.S_arxiv_2611_19371
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2611.19371`: Maximal Rothe cells and maximal inversions

The map `(i, j) ↦ (i, w j)` (with inverse `(i, p) ↦ (i, w⁻¹ p)`) gives a row-preserving bijection
between `inversions w` and `rothe w`. Hence both sets share the same maximum first coordinate `q`.
Because no inversion begins in any row `i > q`, the permutation `w` is strictly increasing on
`{k | q < k}`, so `w` preserves order on all indices strictly above `q`. Within the final
inversion row `q`, every inversion `(q, j)` satisfies `q < j`, so the bijection `(q, j) ↦ (q, w j)`
is order-preserving in the second coordinate as well. Thus `(q, p)` is lexicographically greatest
in `rothe w` if and only if `(q, w⁻¹ p)` is lexicographically greatest in `inversions w`.
-/

namespace OMA.S_arxiv_2611_19371.ProofAux

private lemma mem_rothe_iff_mem_inversions {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    toLex (a, b) ∈ rothe w ↔ toLex (a, w.symm b) ∈ inversions w := by
  simp only [rothe, inversions, Set.mem_ofPred_eq, ofLex_toLex, Equiv.apply_symm_apply]
  exact and_comm

private lemma mem_inversions_iff_mem_rothe {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    toLex (a, b) ∈ inversions w ↔ toLex (a, w b) ∈ rothe w := by
  simp only [rothe, inversions, Set.mem_ofPred_eq, ofLex_toLex, Equiv.symm_apply_apply]
  exact and_comm

private lemma le_iff_apply_le_of_forall_fst_le {n : ℕ} (w : Equiv.Perm (Fin n)) (q : Fin n)
    (hmax : ∀ a ∈ inversions w, (ofLex a).1 ≤ q) :
    ∀ i j : Fin n, q < i → q < j → (i ≤ j ↔ w i ≤ w j) := by
  have hmono : ∀ i j : Fin n, q < i → i < j → w i < w j := by
    intro i j hqi hij
    rcases lt_or_ge (w j) (w i) with hlt | hle
    · have hmem : toLex (i, j) ∈ inversions w := ⟨hij, hlt⟩
      have hle_q : i ≤ q := hmax (toLex (i, j)) hmem
      exact absurd hqi (not_lt.2 hle_q)
    · exact lt_of_le_of_ne hle (fun heq => ne_of_lt hij (w.injective heq))
  intro i j hqi hqj
  constructor
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hmono i j hqi hlt).le
  · intro hwij
    by_contra hnot
    exact not_le.2 (hmono j i hqj (not_le.1 hnot)) hwij

private lemma main_proof : ∀ (n : ℕ) (w : Equiv.Perm (Fin n)) (q p : Fin n),
    IsGreatest (rothe w) (toLex (q, p)) ↔
      IsGreatest (inversions w) (toLex (q, w.symm p)) := by
  intro n w q p
  constructor
  · intro hg
    have hmax : ∀ a ∈ inversions w, (ofLex a).1 ≤ q := by
      intro a ha
      have hrothe : toLex ((ofLex a).1, w (ofLex a).2) ∈ rothe w :=
        (mem_inversions_iff_mem_rothe w (ofLex a).1 (ofLex a).2).1 ha
      exact Prod.Lex.monotone_fst _ _ (hg.2 hrothe)
    have hiff := le_iff_apply_le_of_forall_fst_le w q hmax
    refine ⟨(mem_rothe_iff_mem_inversions w q p).1 hg.1, fun a ha => ?_⟩
    rw [Prod.Lex.le_iff']
    simp only [ofLex_toLex]
    refine ⟨hmax a ha, fun hfst => ?_⟩
    have hrothe : toLex ((ofLex a).1, w (ofLex a).2) ∈ rothe w :=
      (mem_inversions_iff_mem_rothe w (ofLex a).1 (ofLex a).2).1 ha
    have hwp : w (ofLex a).2 ≤ p := (Prod.Lex.toLex_le_toLex'.1 (hg.2 hrothe)).2 hfst
    have hq_lt_j : q < (ofLex a).2 := hfst ▸ ha.1
    have hq_lt_p : q < w.symm p := hg.1.2
    exact (hiff (ofLex a).2 (w.symm p) hq_lt_j hq_lt_p).2 (by rwa [Equiv.apply_symm_apply])
  · intro hg
    have hmax : ∀ a ∈ inversions w, (ofLex a).1 ≤ q :=
      fun a ha => Prod.Lex.monotone_fst _ _ (hg.2 ha)
    have hiff := le_iff_apply_le_of_forall_fst_le w q hmax
    refine ⟨(mem_rothe_iff_mem_inversions w q p).2 hg.1, fun a ha => ?_⟩
    rw [Prod.Lex.le_iff']
    simp only [ofLex_toLex]
    have hinv : toLex ((ofLex a).1, w.symm (ofLex a).2) ∈ inversions w :=
      (mem_rothe_iff_mem_inversions w (ofLex a).1 (ofLex a).2).1 ha
    have hle_lex : toLex ((ofLex a).1, w.symm (ofLex a).2) ≤ toLex (q, w.symm p) := hg.2 hinv
    refine ⟨Prod.Lex.monotone_fst _ _ hle_lex, fun hfst => ?_⟩
    have hws_le : w.symm (ofLex a).2 ≤ w.symm p := (Prod.Lex.toLex_le_toLex'.1 hle_lex).2 hfst
    have hq_lt_1 : q < w.symm (ofLex a).2 := hfst ▸ ha.2
    have hq_lt_2 : q < w.symm p := hg.1.1
    have hw_le : w (w.symm (ofLex a).2) ≤ w (w.symm p) :=
      (hiff (w.symm (ofLex a).2) (w.symm p) hq_lt_1 hq_lt_2).1 hws_le
    simpa only [Equiv.apply_symm_apply] using hw_le

end OMA.S_arxiv_2611_19371.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main :=
  OMA.S_arxiv_2611_19371.ProofAux.main_proof

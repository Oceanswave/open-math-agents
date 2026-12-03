import OMAStatements.S_mo_491065
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-491065` (Semantic counterexample to weakening and cut without a weakening rule)

On the 4-element Heyting chain `Value = Fin 4`, we define the consequence relation
`E Γ x := ((0 : Value) ∉ Γ ∧ (1 : Value) ∈ Γ) → (1 : Value) ≤ x`.

Whenever `0 ∉ Γ` and `1 ∈ Γ`, the accepted values are `{1, 2, 3}`; otherwise every value in
`Fin 4` is accepted. All nine natural-deduction rules in `Rules E` hold: the disjunction
elimination and implication introduction rules preserve the guard `0 ∉ Γ ∧ 1 ∈ Γ` whenever
the newly inserted hypothesis is nonzero. Yet weakening fails (`E ∅ 0` holds while
`¬ E (insert 1 ∅) 0`), and transitivity fails (`E {1} 2` and `E {2} 0` hold while `¬ E {1} 0`).
-/

namespace OMA.S_mo_491065.ProofAux

open OMA.S_mo_491065

private def E : Consequence :=
  fun Γ x => ((0 : Value) ∉ Γ ∧ (1 : Value) ∈ Γ) → (1 : Value) ≤ x

private lemma E_rules : Rules E := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ a ha ⟨h0, _⟩
    have hne : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hval : a.val ≠ 0 := fun h => hne (Fin.ext h)
    change 1 ≤ a.val
    omega
  · intro Γ _
    decide
  · intro Γ a h0 hP
    exact absurd (h0 hP) (by decide)
  · intro Γ a b
    constructor
    · intro h
      exact ⟨fun hP => le_trans (h hP) (min_le_left a b),
        fun hP => le_trans (h hP) (min_le_right a b)⟩
    · rintro ⟨ha, hb⟩ hP
      exact le_min (ha hP) (hb hP)
  · intro Γ a b ha hP
    exact le_trans (ha hP) (le_max_left a b)
  · intro Γ a b hb hP
    exact le_trans (hb hP) (le_max_right a b)
  · intro Γ a b c hab hac hbc ⟨h0, h1⟩
    have hmax : (1 : Value) ≤ max a b := hab ⟨h0, h1⟩
    rcases le_max_iff.mp hmax with ha | hb
    · have ha0 : a ≠ 0 := fun h => absurd (h ▸ ha) (by decide)
      exact hac ⟨fun h => (Finset.mem_insert.mp h).elim (fun h' => ha0 h'.symm) h0,
        Finset.mem_insert_of_mem h1⟩
    · have hb0 : b ≠ 0 := fun h => absurd (h ▸ hb) (by decide)
      exact hbc ⟨fun h => (Finset.mem_insert.mp h).elim (fun h' => hb0 h'.symm) h0,
        Finset.mem_insert_of_mem h1⟩
  · intro Γ a b hab ⟨h0, h1⟩
    unfold implication
    split_ifs with hle
    · decide
    · have ha0 : a ≠ 0 := fun h => by
        subst h
        exact hle (show (0 : ℕ) ≤ b.val by omega)
      exact hab ⟨fun h => (Finset.mem_insert.mp h).elim (fun h' => ha0 h'.symm) h0,
        Finset.mem_insert_of_mem h1⟩
  · intro Γ a b ha hab hP
    have ha1 : (1 : Value) ≤ a := ha hP
    have himp : (1 : Value) ≤ implication a b := hab hP
    unfold implication at himp
    split_ifs at himp with hle
    · exact le_trans ha1 hle
    · exact himp

lemma main_proof :
    ∃ E : Consequence, Rules E ∧
      (∃ Γ a b, E Γ b ∧ ¬ E (insert a Γ) b) ∧
      (∃ a b c, E {a} b ∧ E {b} c ∧ ¬ E {a} c) := by
  refine ⟨E, E_rules, ?_, ?_⟩
  · refine ⟨∅, 1, 0, ?_, ?_⟩
    · intro ⟨_, h1⟩
      exact absurd h1 (by decide)
    · intro h
      exact absurd (h ⟨by decide, by decide⟩) (by decide)
  · refine ⟨1, 2, 0, ?_, ?_, ?_⟩
    · intro _
      decide
    · intro ⟨_, h1⟩
      exact absurd h1 (by decide)
    · intro h
      exact absurd (h ⟨by decide, by decide⟩) (by decide)

end OMA.S_mo_491065.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_491065.main :=
  OMA.S_mo_491065.ProofAux.main_proof

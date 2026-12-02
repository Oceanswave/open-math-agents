import OMAStatements.S_mo_142062
import Mathlib

/-! The uniform word problem for the maximal residually finite quotient of
a one-relator presentation reduces to an effective bound on the order of a
finite separating group and a bounded permutation test. The bound has just
one input, the alphabet size plus the two word lengths. A finite group of
order k acts faithfully on k points, so no multiplication-table limit or
bound on the order of its ambient symmetric group is needed. -/

namespace OMA.R_mo_142062_R1
open OMA.S_mo_142062

/-- A finite computation: test all generator permutations on at most B
points, accepting precisely when every assignment satisfying the relator
also satisfies the test word. -/
def H1 : Prop :=
  ∃ test : ℕ → (ℕ × List (ℕ × Bool) × List (ℕ × Bool)) → Bool,
    Computable₂ test ∧ ∀ (B n : ℕ) (r w : List (Fin n × Bool)),
    test B (n, encodeWord r, encodeWord w) = true ↔
    ∀ k ≤ B, ∀ φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k),
      φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1

/-- Effective finite-separation growth for one-relator presentations,
uniform in the presentation as well as the test word. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (r w : List (Fin n × Bool)),
    ¬ TrivialInRFQuotient r w →
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q),
      Fintype.card Q ≤ B (n+r.length+w.length) ∧
      ∃ φ : FreeGroup (Fin n) →* Q,
        φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1

/-- Transport the left regular action to the standard set of k points. -/
theorem permutation_witness {n : ℕ} {r w : List (Fin n × Bool)}
    {Q : Type} [Group Q] [Fintype Q] (φ : FreeGroup (Fin n) →* Q)
    (hr : φ (FreeGroup.mk r) = 1) (hw : φ (FreeGroup.mk w) ≠ 1) :
    ∃ ψ : FreeGroup (Fin n) →* Equiv.Perm (Fin (Fintype.card Q)),
      ψ (FreeGroup.mk r) = 1 ∧ ψ (FreeGroup.mk w) ≠ 1 := by
  let e := (Fintype.equivFin Q).permCongrHom
  let ι := e.toMonoidHom.comp (MulAction.toPermHom Q Q)
  have inj : Function.Injective ι :=
    e.injective.comp (MulAction.toPerm_injective (α := Q) (β := Q))
  refine ⟨ι.comp φ, by simp [hr], fun h ↦ hw (inj ?_)⟩
  rw [map_one]
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_mo_142062.main := by
  rintro ⟨test,ct,ht⟩ ⟨B,cb,hB⟩
  let size := fun p : ℕ × List (ℕ × Bool) × List (ℕ × Bool) ↦
    p.1 + p.2.1.length + p.2.2.length
  have cs : Computable size := (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).to_comp
  refine ⟨fun p ↦ test (B (size p)) p, ct.comp (cb.comp cs) Computable.id, ?_⟩
  intro n r w
  have sz : size (n,encodeWord r,encodeWord w) = n+r.length+w.length := by simp [size,encodeWord]
  change test (B (size _)) _ = true ↔ _
  rw [sz, ht]
  constructor
  · intro hall
    by_contra h
    obtain ⟨Q, gQ, fQ, hcard, φ, hr, hw⟩ := hB n r w h
    obtain ⟨ψ, hψ, hwψ⟩ := permutation_witness φ hr hw
    exact hwψ (hall _ hcard ψ hψ)
  · intro h k _ φ hr
    exact h _ φ hr

end OMA.R_mo_142062_R1

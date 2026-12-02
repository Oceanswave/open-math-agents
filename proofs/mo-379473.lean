import OMAStatements.S_mo_379473

-- Credit: @Oceanswave

/-!
For any isomorphism `f : x ≅ y`, the object `⟨x, Iso.refl x, f⟩ : DiagonalFiber x y` maps to `f`.
Given `p, q : DiagonalFiber x y`, a compatible isomorphism `a : p.obj ≅ q.obj` is uniquely forced to
be `p.left.trans q.left.symm`, and exists if and only if
`p.left.symm.trans p.right = q.left.symm.trans q.right`. Naturality under a functor `F` follows
immediately from `Functor.mapIso_trans` and `Functor.mapIso_symm`.
-/

open CategoryTheory OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  constructor
  · intro C _ x y f
    constructor
    · refine ⟨⟨x, Iso.refl x, f⟩, ?_⟩
      rw [Iso.refl_symm, Iso.refl_trans]
    · intro p q
      constructor
      · intro h
        refine ⟨p.left.trans q.left.symm, ⟨?_, ?_⟩, ?_⟩
        · rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
        · rw [Iso.trans_assoc, ← h, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
        · rintro b ⟨hb, _⟩
          calc
            b = b.trans (Iso.refl q.obj) := (Iso.trans_refl b).symm
            _ = b.trans (q.left.trans q.left.symm) := by rw [Iso.self_symm_id]
            _ = (b.trans q.left).trans q.left.symm := (Iso.trans_assoc b q.left q.left.symm).symm
            _ = p.left.trans q.left.symm := by rw [hb]
      · rintro ⟨a, ⟨hl, hr⟩, _⟩
        rw [← hl, ← hr, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc]
  · intro C D _ _ F x y p
    rw [Functor.mapIso_trans, Functor.mapIso_symm]
    rfl

import OMAStatements.S_mo_352231

/-!
# Proof of MathOverflow 352231

A continuous map `f : C(X, Y)` corresponds bijectively to a preimage map `P : Opens Y → Opens X`
together with a choice, for each `x : X`, of an element of `profileFiber P x`. Taking
cardinalities via `Cardinal.mk_congr`, `Cardinal.mk_sigma`, and `Cardinal.mk_pi` yields the
exact cardinal sum-of-products formula.
-/

-- Credit: @Oceanswave

open TopologicalSpace Cardinal
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let e : C(X, Y) ≃ Σ P : Opens Y → Opens X, ∀ x : X, OMA.S_mo_352231.profileFiber P x :=
    { toFun := fun f =>
        ⟨fun U => ⟨f ⁻¹' U, U.isOpen.preimage f.continuous⟩, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩
      invFun := fun ⟨P, g⟩ =>
        ⟨fun x => (g x).1, continuous_def.mpr fun s hs => by
          have hpre : (fun x => (g x).1) ⁻¹' s = (P ⟨s, hs⟩ : Set X) :=
            Set.ext fun x => (g x).2 ⟨s, hs⟩
          rw [hpre]
          exact (P ⟨s, hs⟩).isOpen⟩
      left_inv := fun f => ContinuousMap.ext fun _ => rfl
      right_inv := fun ⟨P, g⟩ => by
        suffices ∀ (Q : Opens Y → Opens X) (_ : Q = P)
            (h : ∀ x U, (g x).1 ∈ U ↔ x ∈ Q U),
            (⟨Q, fun x => ⟨(g x).1, h x⟩⟩ :
              Σ P : Opens Y → Opens X, ∀ x : X, OMA.S_mo_352231.profileFiber P x) = ⟨P, g⟩ from
          this _ (funext fun U => Opens.ext (Set.ext fun x => (g x).2 U)) (fun _ _ => Iff.rfl)
        rintro Q rfl h
        rfl }
  calc #(C(X, Y))
      = #(Σ P : Opens Y → Opens X, ∀ x : X, OMA.S_mo_352231.profileFiber P x) :=
        Cardinal.mk_congr e
    _ = Cardinal.sum (fun P : Opens Y → Opens X =>
          #(∀ x : X, OMA.S_mo_352231.profileFiber P x)) := Cardinal.mk_sigma _
    _ = Cardinal.sum (fun P : Opens Y → Opens X =>
          Cardinal.prod fun x : X => #(OMA.S_mo_352231.profileFiber P x)) := by
        simp_rw [Cardinal.mk_pi]

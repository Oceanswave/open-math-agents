import OMAStatements.S_mo_441514
import Mathlib

-- Credit: @Oceanswave
/-! Refutation of `mo-441514`: the `ℤ/2ℤ` writer monad `X ↦ Bool × X` is a polynomial monad
admitting a nontrivial natural section of `Term.interpret` (mapping `(false, x)` to
`node true (node true (leaf x))`), yet it is not free because `v = (true, ())` satisfies
`bind v (const v) = pure ()`, which has no non-leaf solution in any free monad. -/

namespace OMA.P_mo_441514

open OMA.S_mo_441514

def boolSig : Signature where
  Shape := Bool
  Pos _ := Unit

def z2Monad : PolyMonad boolSig where
  pure x := ⟨false, fun _ => x⟩
  bind a f := ⟨xor a.1 (f (a.2 ())).1, (f (a.2 ())).2⟩
  pure_bind x f := Sigma.ext (by cases (f x).1 <;> rfl) HEq.rfl
  bind_pure a := by
    rcases a with ⟨s, _⟩
    exact Sigma.ext (by cases s <;> rfl) (heq_of_eq (funext fun () => rfl))
  bind_assoc a f g :=
    Sigma.ext (Bool.xor_assoc a.1 (f (a.2 ())).1 (g ((f (a.2 ())).2 ())).1) HEq.rfl
  bind_map a _ := by
    rcases a with ⟨s, _⟩
    exact Sigma.ext (by cases s <;> rfl) (heq_of_eq (funext fun () => rfl))

def z2Beta (X : Type) : boolSig.Obj X → Term boolSig X
  | ⟨false, a⟩ => .node true fun _ => .node true fun _ => .leaf (a ())
  | ⟨true, a⟩ => .node true fun _ => .leaf (a ())

theorem hasQuine_z2Monad : HasQuine z2Monad := by
  refine ⟨z2Beta, ?_, ?_, ?_⟩
  · intro _ _ _ ⟨s, _⟩
    cases s <;> rfl
  · intro _ ⟨s, _⟩
    cases s <;> exact Sigma.ext rfl (heq_of_eq (funext fun () => rfl))
  · refine ⟨Unit, ⟨false, fun _ => ()⟩, ?_⟩
    intro h
    cases h

theorem not_isFree_z2Monad : ¬ IsFree z2Monad := by
  rintro ⟨_, e, hpure, hbind⟩
  let v : boolSig.Obj Unit := ⟨true, fun _ => ()⟩
  have hv : z2Monad.bind v (fun _ => v) = z2Monad.pure () := rfl
  have hsub : Term.subst (fun _ => e Unit v) (e Unit v) = Term.leaf () := by
    calc Term.subst (fun _ => e Unit v) (e Unit v)
        = e Unit (z2Monad.bind v (fun _ => v)) := (hbind Unit Unit v (fun _ => v)).symm
      _ = e Unit (z2Monad.pure ()) := by rw [hv]
      _ = Term.leaf () := hpure Unit ()
  have hleaf : e Unit v = Term.leaf () := by
    cases ht : e Unit v with
    | leaf u =>
      cases u
      rfl
    | node _ _ =>
      rw [ht] at hsub
      cases hsub
  have heq : v = z2Monad.pure () := (e Unit).injective (hleaf.trans (hpure Unit ()).symm)
  have htrue : true = false := congrArg Sigma.fst heq
  cases htrue

end OMA.P_mo_441514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := fun h =>
  OMA.P_mo_441514.not_isFree_z2Monad
    (h OMA.P_mo_441514.boolSig OMA.P_mo_441514.z2Monad OMA.P_mo_441514.hasQuine_z2Monad)

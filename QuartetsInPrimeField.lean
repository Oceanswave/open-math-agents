import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
namespace PowerfulEuclid.CoefficientGrowth
open Finset

def signInverseOrbit {F:Type*} [Field F] [DecidableEq F] (x:F):Finset F:={x,-x,x⁻¹,-x⁻¹}

theorem signInverseOrbit_eq {F:Type*} [Field F] [DecidableEq F] {x y:F}:
    signInverseOrbit y=signInverseOrbit x ↔ y∈signInverseOrbit x:=by
  constructor
  · intro eq
    rw [←eq];simp [signInverseOrbit]
  · intro mem
    simp only [signInverseOrbit,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> ext u <;>
      simp only [signInverseOrbit,mem_insert,mem_singleton,neg_neg,inv_inv,inv_neg] <;> tauto

theorem cardinal_four_orbits {F:Type*} [Field F] [DecidableEq F] (S:Finset F)
    (free:∀x∈S,x≠-x ∧ x≠x⁻¹ ∧ x≠-x⁻¹) (closed:∀x∈S,∀y∈signInverseOrbit x,y∈S):4∣S.card:=by
  classical
  rw [card_eq_sum_card_image signInverseOrbit S]
  apply dvd_sum
  intro set mem
  obtain ⟨x,hx,rfl⟩:=mem_image.mp mem
  have fiber:S.filter (fun y=>signInverseOrbit y=signInverseOrbit x)=signInverseOrbit x:=by
    ext y
    simp only [mem_filter,signInverseOrbit_eq]
    exact and_iff_right_of_imp (closed x hx y)
  rw [fiber]
  obtain ⟨a,b,c⟩:=free x hx
  have d:-x≠x⁻¹:=by intro eq;exact c (by rw [←eq,neg_neg])
  have e:-x≠-x⁻¹:=by simpa using b
  have g:x⁻¹≠-x⁻¹:=by
    intro eq
    have v:=congrArg (Inv.inv:F→F) eq
    exact a (by simpa only [inv_inv,inv_neg] using v)
  simp [signInverseOrbit,a,b,c,d,e,g]
#print axioms cardinal_four_orbits
end PowerfulEuclid.CoefficientGrowth

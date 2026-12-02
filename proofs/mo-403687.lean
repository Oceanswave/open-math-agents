import OMAStatements.S_mo_403687
import Mathlib

-- Credit: @Oceanswave

/-!
Transitivity of the general linear group on nonzero vectors of a finite-dimensional vector space:
choose complements `Qx` and `Qy` of the one-dimensional spans `K ∙ x` and `K ∙ y`, match the lines
via `K` sending `x` to `y`, match the complements via equality of `finrank`, and combine the two
isomorphisms through `Submodule.prodEquivOfIsCompl`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  let Px : Submodule K V := Submodule.span K {x}
  let Py : Submodule K V := Submodule.span K {y}
  obtain ⟨Qx, hQx⟩ := Submodule.exists_isCompl Px
  obtain ⟨Qy, hQy⟩ := Submodule.exists_isCompl Py
  let ex : K ≃ₗ[K] Px := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let ey : K ≃ₗ[K] Py := LinearEquiv.toSpanNonzeroSingleton K V y hy
  let eP : Px ≃ₗ[K] Py := ex.symm.trans ey
  have hfin : Module.finrank K Qx = Module.finrank K Qy := by
    have hx_sum := Submodule.finrank_add_eq_of_isCompl hQx
    have hy_sum := Submodule.finrank_add_eq_of_isCompl hQy
    have hP_eq : Module.finrank K Px = Module.finrank K Py := eP.finrank_eq
    omega
  let eQ : Qx ≃ₗ[K] Qy := LinearEquiv.ofFinrankEq _ _ hfin
  refine ⟨(Submodule.prodEquivOfIsCompl Px Qx hQx).symm.trans
    ((eP.prodCongr eQ).trans (Submodule.prodEquivOfIsCompl Py Qy hQy)), ?_⟩
  have hx_mem : x ∈ Px := Submodule.mem_span_singleton_self x
  have hy_mem : y ∈ Py := Submodule.mem_span_singleton_self y
  have hpx : ex 1 = ⟨x, hx_mem⟩ := LinearEquiv.toSpanNonzeroSingleton_one K V x hx
  have hpy : ey 1 = ⟨y, hy_mem⟩ := LinearEquiv.toSpanNonzeroSingleton_one K V y hy
  have heP : eP ⟨x, hx_mem⟩ = ⟨y, hy_mem⟩ := by
    dsimp only [eP]
    rw [← hpx, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hpy]
  have h1 : (Submodule.prodEquivOfIsCompl Px Qx hQx).symm x = (⟨x, hx_mem⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left Px Qx hQx ⟨x, hx_mem⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply]
  dsimp only
  rw [heP, map_zero, Submodule.coe_prodEquivOfIsCompl']
  exact add_zero y

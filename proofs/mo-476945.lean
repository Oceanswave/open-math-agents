import OMAStatements.S_mo_476945
import Mathlib

-- Credit: @Oceanswave
/-! A bijection `e : X ≃ Y` preserves and reflects local minima of all real-valued objectives
if and only if both `e` and `e.symm` are continuous. Continuity directly transports local minima
via `IsLocalMin.comp_continuous`; conversely, testing on the two-valued indicator of an open set
`U` (`0` on `U`, `-1` off `U`) forces `e.symm ⁻¹' U` to be a neighborhood of each of its points,
and symmetry yields continuity of `e`. -/

namespace OMA.RefutB43_mo_476945

private lemma continuous_symm_of_localMin {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ β)
    (h : ∀ (f : α → ℝ) (x : α), IsLocalMin f x → IsLocalMin (f ∘ e.symm) (e x)) :
    Continuous e.symm := by
  refine ⟨fun U hU => ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let x : α := e.symm y
  have hx : x ∈ U := hy
  let f : α → ℝ := fun z => @ite ℝ (z ∈ U) (Classical.propDecidable _) 0 (-1)
  have hfx : f x = 0 := if_pos hx
  have hfmin : IsLocalMin f x := by
    change ∀ᶠ z in nhds x, f x ≤ f z
    refine Filter.eventually_of_mem (hU.mem_nhds hx) ?_
    intro z hz
    have hfz : f z = 0 := if_pos hz
    rw [hfx, hfz]
  have hgym : IsLocalMin (f ∘ e.symm) (e x) := h f x hfmin
  have hex : e x = y := e.apply_symm_apply y
  rw [hex] at hgym
  change {w : β | (f ∘ e.symm) y ≤ (f ∘ e.symm) w} ∈ nhds y at hgym
  refine Filter.mem_of_superset hgym ?_
  intro w hw
  have hle : (0 : ℝ) ≤ f (e.symm w) := by
    have hw' : f x ≤ f (e.symm w) := hw
    rwa [hfx] at hw'
  change e.symm w ∈ U
  by_contra hnot
  have hneg : f (e.symm w) = -1 := if_neg hnot
  rw [hneg] at hle
  norm_num at hle

private lemma localMin_iff_homeomorph (X Y : Type) [MetricSpace X] [MetricSpace Y] (e : X ≃ Y) :
    (∀ (f : X → ℝ) (x : X), IsLocalMin f x ↔ IsLocalMin (f ∘ e.symm) (e x)) ↔
      Continuous e ∧ Continuous e.symm := by
  constructor
  · intro h
    refine ⟨?_, continuous_symm_of_localMin e fun f x hf => (h f x).mp hf⟩
    refine continuous_symm_of_localMin e.symm fun g y hg => ?_
    have hcomp : (g ∘ e) ∘ e.symm = g := funext fun z => congrArg g (e.apply_symm_apply z)
    have hge : IsLocalMin ((g ∘ e) ∘ e.symm) (e (e.symm y)) := by
      rwa [hcomp, e.apply_symm_apply]
    exact (h (g ∘ e) (e.symm y)).mpr hge
  · rintro ⟨he, he_symm⟩ f x
    constructor
    · intro hf
      have hf' : IsLocalMin f (e.symm (e x)) := by
        rwa [e.symm_apply_apply]
      exact hf'.comp_continuous he_symm.continuousAt
    · intro hfe
      have hcomp : (f ∘ e.symm) ∘ e = f := funext fun z => congrArg f (e.symm_apply_apply z)
      have h' := hfe.comp_continuous (he.continuousAt (x := x))
      rwa [hcomp] at h'

end OMA.RefutB43_mo_476945

theorem OMA.solution : type_of% @OMA.S_mo_476945.main :=
  OMA.RefutB43_mo_476945.localMin_iff_homeomorph

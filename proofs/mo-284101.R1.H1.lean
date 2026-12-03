import OMAReductions.R_mo_284101_R1
import Mathlib

/-!
If a free analytic filter decided every set, complementing the bits would
exchange the filter with its complement. Both would be analytic, making the
filter Borel by Suslin's theorem. On a nonempty finite cylinder its codes
would then be residual. Flipping every bit outside the cylinder's finite
support preserves the cylinder and residual sets, but reverses membership.
-/

open Set Filter Topology OMA.S_mo_284101

private def flipOutside {X : Type} (s : Finset X) [DecidableEq X] : (X → Bool) ≃ₜ (X → Bool) where
  toFun b x := if x ∈ s then b x else !(b x)
  invFun b x := if x ∈ s then b x else !(b x)
  left_inv b := by ext x; by_cases h : x ∈ s <;> simp [h]
  right_inv b := by ext x; by_cases h : x ∈ s <;> simp [h]
  continuous_toFun := continuous_pi fun x => by
    by_cases h : x ∈ s
    · simpa [h] using (continuous_apply x : Continuous fun b : X → Bool => b x)
    · simpa [h,Function.comp_def] using (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply x)
  continuous_invFun := continuous_pi fun x => by
    by_cases h : x ∈ s
    · simpa [h] using (continuous_apply x : Continuous fun b : X → Bool => b x)
    · simpa [h,Function.comp_def] using (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply x)

private theorem positive_iff_no_compl {X : Type} (F : Filter X) (A : Set X) :
    IsPositive F A ↔ Aᶜ ∉ F := by
  refine ⟨fun h hc => ?_, fun h U hu => ?_⟩
  · obtain ⟨x,ha,hc⟩ := h _ hc
    exact hc ha
  · by_contra hn
    exact h (mem_of_superset hu fun x hx ha => hn ⟨x,ha,hx⟩)

theorem OMA.solution : OMA.R_mo_284101_R1.H1 := by
  classical
  intro X _ F ne analytic free
  let : F.NeBot := ne
  let : PolishSpace (X → Bool) :=
    {toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance}
  borelize (X → Bool)
  by_contra no
  have decision (A : Set X) : Aᶜ ∈ F ↔ A ∉ F := by
    refine ⟨fun hc ha => ?_,fun hn => ?_⟩
    · have := inter_mem ha hc
      simpa using this
    · by_contra h
      exact no ⟨A,(positive_iff_no_compl F _).2 h,
        (positive_iff_no_compl F _).2 (by simpa using hn)⟩
  let S := {b : X → Bool | representedSet b ∈ F}
  have rev (I : Finset X) (b : X → Bool) :
      flipOutside I b ∈ S ↔ b ∉ S := by
    change representedSet (flipOutside I b) ∈ F ↔ representedSet b ∉ F
    rw [← decision]
    apply Filter.congr_sets
    have h := (le_cofinite_iff_compl_singleton_mem.mpr free) I.finite_toSet.compl_mem_cofinite
    filter_upwards [h] with x hx
    change x ∉ I at hx
    change (if x ∈ I then b x else !(b x)) = true ↔ ¬ b x = true
    simp [hx]
  have ac : MeasureTheory.AnalyticSet Sᶜ := by
    have h : Sᶜ = (flipOutside (∅ : Finset X)) ⁻¹' S := by ext b; exact (rev ∅ b).symm
    rw [h]; exact (show MeasureTheory.AnalyticSet S from analytic).preimage (flipOutside ∅).continuous
  obtain ⟨U,uo,eq⟩ := ((show MeasureTheory.AnalyticSet S from analytic).measurableSet_of_compl ac).baireMeasurableSet.residualEq_isOpen
  have agree (I : Finset X) : ∀ᵇ b : X → Bool, (b ∈ S ↔ b ∈ U) ∧
      (flipOutside I b ∈ S ↔ flipOutside I b ∈ U) := by
    have tm := tendsto_residual_of_isOpenMap (flipOutside I).continuous (flipOutside I).isOpenMap
    exact eq.mem_iff.and (tm.eventually eq.mem_iff)
  have nonempty : U.Nonempty := by
    by_contra empty
    obtain ⟨b,_,h,k⟩ := (dense_of_mem_residual (agree ∅)).inter_open_nonempty univ isOpen_univ univ_nonempty
    have bn : b ∉ S := fun bs => empty ⟨b,h.mp bs⟩
    exact empty ⟨_,k.mp ((rev ∅ b).mpr bn)⟩
  obtain ⟨b,hb⟩ := nonempty
  have nh := uo.mem_nhds hb
  rw [nhds_pi,Filter.mem_pi'] at nh
  obtain ⟨I,t,ht,sub⟩ := nh
  let V := {z : X → Bool | ∀ i ∈ I, z i = b i}
  have vo : IsOpen V := by
    rw [show V = ⋂ i ∈ I, {z : X → Bool | z i = b i} by ext z; simp [V]]
    apply isOpen_biInter_finset
    intro i _
    exact (isOpen_discrete ({b i} : Set Bool)).preimage (continuous_apply i : Continuous (fun z : X → Bool => z i))
  have inside (z : X → Bool) (hz : z ∈ V) : z ∈ U := by
    apply sub
    intro i hi
    rw [hz i hi]
    exact mem_of_mem_nhds (ht i)
  obtain ⟨z,hz,az⟩ := (dense_of_mem_residual (agree I)).inter_open_nonempty V vo ⟨b,fun _ _ => rfl⟩
  have flipped : flipOutside I z ∈ V := by
    intro i hi
    change (if i ∈ I then z i else !(z i)) = b i
    simpa [hi] using hz i hi
  exact ((rev I z).mp (az.2.mpr (inside _ flipped))) (az.1.mpr (inside z hz))

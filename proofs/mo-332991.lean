import OMAStatements.S_mo_332991
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_332991 in
theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l (1 : ℝ), ?_⟩
    intro v v' h
    funext i
    apply PiLp.ext
    intro l
    have hl := h i l
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      map_one, one_mul, one_mul] at hl
    exact hl
  · intro k hsum q
    have hex : ∃ i : Fin n, k i < d := by
      by_contra hall
      push Not at hall
      have hge : n * d ≤ ∑ i : Fin n, k i := by
        calc
          n * d = ∑ _i : Fin n, d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin n, k i := Finset.sum_le_sum fun i _ => hall i
      omega
    obtain ⟨i, hi⟩ := hex
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i))
    have hWne : W ≠ ⊤ := by
      intro htop
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ k i := by
        calc
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
              Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
            (finrank_top ℝ (EuclideanSpace ℝ (Fin d))).symm
          _ = Module.finrank ℝ W := by rw [htop]
          _ ≤ Fintype.card (Fin (k i)) := finrank_range_le_card (R := ℝ) (q i)
          _ = k i := Fintype.card_fin (k i)
      rw [finrank_euclideanSpace_fin] at hfin
      omega
    refine ⟨i, W, hWne, W.reflection, ?_⟩
    intro v hv_norm hv_inj hv_out hv_avoid
    let v' : Fin n → EuclideanSpace ℝ (Fin d) := Function.update v i (W.reflection (v i))
    refine ⟨v', ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only [v']
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, W.reflection.norm_map, hv_norm j]
      · rw [Function.update_of_ne hj]
        exact hv_norm j
    · intro j₁ j₂ hjj
      dsimp only [v'] at hjj
      by_cases h1 : j₁ = i
      · by_cases h2 : j₂ = i
        · exact h1.trans h2.symm
        · subst h1
          rw [Function.update_self, Function.update_of_ne h2] at hjj
          exact absurd hjj.symm (hv_avoid j₂ h2)
      · by_cases h2 : j₂ = i
        · subst h2
          rw [Function.update_of_ne h1, Function.update_self] at hjj
          exact absurd hjj (hv_avoid j₁ h1)
        · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hjj
          exact hv_inj hjj
    · intro heq
      have hvi : W.reflection (v i) = v i := by
        have h1 := congrFun heq i
        dsimp only [v'] at h1
        rwa [Function.update_self] at h1
      exact hv_out ((W.reflection_eq_self_iff (v i)).mp hvi)
    · intro j l
      dsimp only [v']
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have hqW : q j l ∈ W := Submodule.subset_span (Set.mem_range_self l)
        conv_lhs => rw [← W.reflection_mem_subspace_eq_self hqW]
        exact LinearIsometryEquiv.inner_map_map W.reflection (q j l) (v j)
      · rw [Function.update_of_ne hj]

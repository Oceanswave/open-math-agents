import OMAStatements.S_mo_20713

-- Credit: @Oceanswave
/-! Disproof of `mo-20713`: `polyMap (X 0) * 1` would lie in `constants`, forcing `X 0 = C c` in `ℚ[X₀, X₁]`. -/

open OMA.S_mo_20713 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20713.main) := by
  rintro ⟨m, hm⟩
  let _ : Module R ModConstants := m
  have h1 : (1 : Localized) ∈ constants := ⟨1, map_one (polyMap.comp MvPolynomial.C)⟩
  have h0 : (QuotientAddGroup.mk' constants (1 : Localized) : ModConstants) = 0 :=
    (QuotientAddGroup.eq_zero_iff (1 : Localized)).mpr h1
  have hX : polyMap (MvPolynomial.X 0) ∈ constants := by
    have h := hm (MvPolynomial.X 0) 1
    rw [mul_one] at h
    change QuotientAddGroup.mk' constants (polyMap (MvPolynomial.X 0)) =
      (MvPolynomial.X 0 : R) • (QuotientAddGroup.mk' constants (1 : Localized) : ModConstants) at h
    rw [h0, m.smul_zero] at h
    exact (QuotientAddGroup.eq_zero_iff _).mp h
  rcases hX with ⟨c, hc⟩
  rcases (IsLocalization.eq_iff_exists denominators Localized).mp hc with ⟨⟨d, hd⟩, hdeq⟩
  rcases hd with ⟨p, hpS, rfl⟩
  have hp0 : p ≠ 0 := by
    refine Submonoid.closure_induction (fun _ h => h.1) one_ne_zero ?_ hpS
    intro _ _ _ _ ha hb
    exact mul_ne_zero ha hb
  have hpeq : p * MvPolynomial.C c = p * MvPolynomial.X 0 := by
    apply MvPolynomial.coe_injective (Fin 2) ℚ
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    exact hdeq
  have hce : MvPolynomial.C c = (MvPolynomial.X 0 : R) := mul_left_cancel₀ hp0 hpeq
  have h0' := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) hce
  have h1' := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))) hce
  simp only [MvPolynomial.eval_C, MvPolynomial.eval_X] at h0' h1'
  exact zero_ne_one (h0'.symm.trans h1')

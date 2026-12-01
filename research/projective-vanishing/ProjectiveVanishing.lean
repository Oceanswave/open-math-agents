import Mathlib

namespace ProjectiveVanishing

variable {R : Type*} [CommRing R] (𝒜 : ℕ → Submodule ℤ R) [GradedRing 𝒜]

def visible (A : HomogeneousIdeal 𝒜) (B : Ideal R) : Set (Ideal R) :=
  {P | P.IsHomogeneous 𝒜 ∧ A.toIdeal ≤ P ∧ P.IsPrime ∧ ¬ B ≤ P}

/-- Restricting to primes which miss an ideal takes one ideal quotient of the radical. -/
theorem intersection_eq_colon (A : HomogeneousIdeal 𝒜) (B : Ideal R) :
    sInf (visible 𝒜 A B) = A.toIdeal.radical.colon (B : Set R) := by
  ext x
  rw [Ideal.mem_sInf, Submodule.mem_colon]
  constructor
  · intro hx b hb
    rw [A.isHomogeneous.radical_eq, Ideal.mem_sInf]
    rintro P ⟨hhom, hAP, hp⟩
    by_cases hBP : B ≤ P
    · exact P.mul_mem_left x (hBP hb)
    · exact P.mul_mem_right b (hx ⟨hhom, hAP, hp, hBP⟩)
  · rintro hx P ⟨_, hAP, hp, hBP⟩
    obtain ⟨b, hb, hout⟩ := SetLike.not_le_iff_exists.mp hBP
    have hle : A.toIdeal.radical ≤ P := hp.radical ▸ Ideal.radical_mono hAP
    exact (hp.mem_or_mem (hle (hx b hb))).resolve_right hout

lemma relevant_iff (P : Ideal R) :
    ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ P ↔
      ∃ (i : ℕ) (y : R), 0 < i ∧ y ∈ 𝒜 i ∧ y ∉ P := by
  constructor
  · intro h
    by_contra! hn
    apply h
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    rintro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨pos, mem⟩ := Set.mem_iUnion.mp hi
    exact hn i y pos mem
  · rintro ⟨i, y, hi, hy, hout⟩ h
    exact hout (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hy))

/-- The vanishing ideal in the exact form used in the question. -/
theorem projective_vanishing (A : HomogeneousIdeal 𝒜) :
    Ideal.span {x : R | (∃ i : ℕ, x ∈ 𝒜 i) ∧ ∀ P : HomogeneousIdeal 𝒜,
      P.toIdeal.IsPrime → (∃ (i : ℕ) (y : R), 0 < i ∧ y ∈ 𝒜 i ∧ y ∉ P.toIdeal) →
      A.toIdeal ≤ P.toIdeal → x ∈ P.toIdeal} =
      A.toIdeal.radical.colon ((HomogeneousIdeal.irrelevant 𝒜).toIdeal : Set R) := by
  rw [← intersection_eq_colon]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨_, hx⟩
    apply Ideal.mem_sInf.mpr
    rintro P ⟨hhom, hAP, hp, hBP⟩
    exact hx ⟨P, hhom⟩ hp ((relevant_iff 𝒜 P).mp hBP) hAP
  · intro x hx
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    apply Ideal.sum_mem
    intro i _
    apply Ideal.subset_span
    refine ⟨⟨i, Subtype.prop _⟩, ?_⟩
    intro P hp hrel hAP
    exact P.isHomogeneous i (Ideal.mem_sInf.mp hx ⟨P.isHomogeneous, hAP, hp,
      (relevant_iff 𝒜 P.toIdeal).mpr hrel⟩)

/-- A component containing the excluded ideal disappears even if another component survives. -/
theorem discard_component (P Q : HomogeneousIdeal 𝒜) (B : Ideal R)
    (hp : P.toIdeal.IsPrime) (hvis : ¬ B ≤ P.toIdeal) (hin : B ≤ Q.toIdeal) :
    sInf (visible 𝒜 (P ⊓ Q) B) = P.toIdeal := by
  have hP : P.toIdeal ∈ visible 𝒜 (P ⊓ Q) B :=
    ⟨P.isHomogeneous, (show P.toIdeal ⊓ Q.toIdeal ≤ P.toIdeal from inf_le_left), hp, hvis⟩
  apply le_antisymm (sInf_le hP)
  apply le_sInf
  rintro J ⟨_, hAJ, hj, hBJ⟩ x hx
  obtain ⟨b, hb, hout⟩ := SetLike.not_le_iff_exists.mp hBJ
  exact (hj.mem_or_mem (hAJ (show x * b ∈ (P ⊓ Q).toIdeal from
    ⟨P.toIdeal.mul_mem_right b hx, Q.toIdeal.mul_mem_left x (hin hb)⟩))).resolve_right hout

noncomputable section IntegerPolynomial

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev PolynomialRing := MvPolynomial (Fin 2) ℤ
abbrev standardGrading := homogeneousSubmodule (Fin 2) ℤ
private abbrev reduceModTwo : PolynomialRing →+* MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.map (Int.castRingHom (ZMod 2))

private def evenCoefficients : HomogeneousIdeal standardGrading :=
  ⟨RingHom.ker reduceModTwo, by
    intro n p hp
    change reduceModTwo p = 0 at hp
    change reduceModTwo (MvPolynomial.decomposition.decompose' p n : PolynomialRing) = 0
    rw [MvPolynomial.decomposition.decompose'_apply]
    ext d
    have hd := congrArg (MvPolynomial.coeff d) hp
    simp only [reduceModTwo, coeff_map, coeff_zero] at hd ⊢
    rw [coeff_homogeneousComponent]
    split <;> simp_all⟩

/-- A radical ideal with a nonempty projective zero locus and strictly larger vanishing ideal. -/
theorem nonempty_counterexample :
    ∃ A : HomogeneousIdeal standardGrading, A.toIdeal.radical = A.toIdeal ∧
      (visible standardGrading A (HomogeneousIdeal.irrelevant standardGrading).toIdeal).Nonempty ∧
      A.toIdeal < sInf (visible standardGrading A (HomogeneousIdeal.irrelevant standardGrading).toIdeal) ∧
      ∃ Q : Ideal PolynomialRing, Q.IsPrime ∧ A.toIdeal ≤ Q ∧
        ∀ J ∈ visible standardGrading A (HomogeneousIdeal.irrelevant standardGrading).toIdeal, ¬ J ≤ Q := by
  let P := evenCoefficients
  let Q := HomogeneousIdeal.irrelevant standardGrading
  have hp : P.toIdeal.IsPrime := RingHom.ker_isPrime reduceModTwo
  have hq : Q.toIdeal.IsPrime := RingHom.ker_isPrime (GradedRing.projZeroRingHom standardGrading)
  have hx : (X 0 : PolynomialRing) ∈ Q.toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem standardGrading (by decide : 0 < 1) (isHomogeneous_X ℤ (0 : Fin 2))
  have hvisible : ¬ Q.toIdeal ≤ P.toIdeal := by
    intro h
    have hzero : reduceModTwo (X 0) = 0 := h hx
    simp [reduceModTwo] at hzero
  have htwo : (2 : PolynomialRing) ∈ P.toIdeal := by
    change reduceModTwo 2 = 0
    rw [map_ofNat]
    exact CharP.cast_eq_zero _ 2
  have hout : (2 : PolynomialRing) ∉ Q.toIdeal := by
    change GradedRing.projZeroRingHom standardGrading 2 ≠ 0
    rw [map_ofNat]
    norm_num
  have hvan := discard_component standardGrading P Q Q.toIdeal hp hvisible le_rfl
  refine ⟨P ⊓ Q, ?_, ⟨P.toIdeal, P.isHomogeneous, ?_, hp, hvisible⟩, ?_,
    Q.toIdeal, hq, (show P.toIdeal ⊓ Q.toIdeal ≤ Q.toIdeal from inf_le_right), ?_⟩
  · change (P.toIdeal ⊓ Q.toIdeal).radical = P.toIdeal ⊓ Q.toIdeal
    rw [Ideal.radical_inf, hp.radical, hq.radical]
  · exact (inf_le_left : P.toIdeal ⊓ Q.toIdeal ≤ P.toIdeal)
  · rw [hvan]
    exact lt_of_le_not_ge (show P.toIdeal ⊓ Q.toIdeal ≤ P.toIdeal from inf_le_left)
      (fun h => hout ((h htwo).2))
  · intro J hJ hle
    have hPJ : P.toIdeal ≤ J := hvan ▸ sInf_le hJ
    exact hout (hle (hPJ htwo))

end IntegerPolynomial

#print axioms intersection_eq_colon
#print axioms projective_vanishing
#print axioms discard_component
#print axioms nonempty_counterexample
end ProjectiveVanishing

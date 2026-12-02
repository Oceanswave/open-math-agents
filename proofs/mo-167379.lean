import OMAStatements.S_mo_167379
import Mathlib

-- Credit: @Oceanswave

/-!
For any `m × n` real matrix `A`, the range of `Aᵀ.mulVecLin : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)`
equals the row space `Submodule.span ℝ (Set.range A.row)`. Multiplying `M` on the left by an
invertible matrix `P` precomposes `Mᵀ.mulVecLin` with the automorphism `Pᵀ.mulVecLin` and hence
preserves the row space. Conversely, if a matrix `R` has the same row space as `M`, splitting
`Fin m → ℝ` into complements of `ker Mᵀ.mulVecLin` and `ker Rᵀ.mulVecLin` (which have equal
finrank by rank-nullity) produces an automorphism `e` with `Mᵀ.mulVecLin ∘ e = Rᵀ.mulVecLin`,
whose transposed matrix `P = (toMatrix' e)ᵀ` is invertible and satisfies `P * M = R`.
-/

open Matrix
open scoped Matrix

private lemma range_transpose_mulVecLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ (Set.range A.row) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hvec : Aᵀ.mulVecLin v = ∑ i : Fin m, v i • A.row i := by
      ext
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hvec]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl

private lemma bijective_rangeRestrict_of_isCompl {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) {U : Submodule ℝ V}
    (hU : IsCompl (LinearMap.ker f) U) :
    Function.Bijective (f.rangeRestrict.comp U.subtype) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hker : (x : V) - (y : V) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hmem : (x : V) - (y : V) ∈ LinearMap.ker f ⊓ U := ⟨hker, U.sub_mem x.2 y.2⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  · rintro ⟨_, ⟨v, rfl⟩⟩
    obtain ⟨⟨k, u⟩, hku⟩ := (Submodule.prodEquivOfIsCompl (LinearMap.ker f) U hU).surjective v
    refine ⟨u, Subtype.ext ?_⟩
    change f u = f v
    rw [← hku, Submodule.coe_prodEquivOfIsCompl']
    dsimp only
    rw [map_add, LinearMap.mem_ker.mp k.2, zero_add]

private lemma exists_equiv_comp_eq {m n : ℕ}
    (f g : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hrange : LinearMap.range f = LinearMap.range g) :
    ∃ e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ), ∀ v, f (e v) = g v := by
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨U₂, hU₂⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  let f₁ : U₁ →ₗ[ℝ] LinearMap.range f := f.rangeRestrict.comp U₁.subtype
  let g₂ : U₂ →ₗ[ℝ] LinearMap.range g := g.rangeRestrict.comp U₂.subtype
  have hf₁ : Function.Bijective f₁ := bijective_rangeRestrict_of_isCompl f hU₁
  have hg₂ : Function.Bijective g₂ := bijective_rangeRestrict_of_isCompl g hU₂
  let eU : U₂ ≃ₗ[ℝ] U₁ :=
    (LinearEquiv.ofBijective g₂ hg₂).trans
      ((LinearEquiv.ofEq _ _ hrange.symm).trans (LinearEquiv.ofBijective f₁ hf₁).symm)
  have hfeU : ∀ u : U₂, f (eU u) = g u := by
    intro u
    have h := (LinearEquiv.ofBijective f₁ hf₁).apply_symm_apply
      (LinearEquiv.ofEq _ _ hrange.symm (g₂ u))
    exact congrArg Subtype.val h
  have hker_dim : Module.finrank ℝ (LinearMap.ker g) = Module.finrank ℝ (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange] at h1
    omega
  let eK : LinearMap.ker g ≃ₗ[ℝ] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq (LinearMap.ker g) (LinearMap.ker f) hker_dim
  let p₁ := Submodule.prodEquivOfIsCompl (LinearMap.ker f) U₁ hU₁
  let p₂ := Submodule.prodEquivOfIsCompl (LinearMap.ker g) U₂ hU₂
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := p₂.symm.trans ((eK.prodCongr eU).trans p₁)
  refine ⟨e, fun v => ?_⟩
  obtain ⟨⟨k, u⟩, rfl⟩ := p₂.surjective v
  have hp₂ : p₂ (k, u) = (k : Fin m → ℝ) + (u : Fin m → ℝ) := rfl
  have he : e (p₂ (k, u)) = (eK k : Fin m → ℝ) + (eU u : Fin m → ℝ) := by
    dsimp only [e]
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
    rfl
  rw [he, hp₂, map_add, map_add, LinearMap.mem_ker.mp (eK k).2, LinearMap.mem_ker.mp k.2,
    zero_add, zero_add, hfeU u]

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, hedge⟩
    refine ⟨(u.val * M).row, hedge, ?_⟩
    rw [← range_transpose_mulVecLin, ← range_transpose_mulVecLin]
    ext
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨u.valᵀ *ᵥ v, by rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨u.invᵀ *ᵥ v, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one, Matrix.mul_one]
  · rintro ⟨rows, hedge, hspan⟩
    let R : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    have hrange : LinearMap.range Mᵀ.mulVecLin = LinearMap.range Rᵀ.mulVecLin := by
      rw [range_transpose_mulVecLin, range_transpose_mulVecLin]
      exact hspan.symm
    obtain ⟨e, he⟩ := exists_equiv_comp_eq Mᵀ.mulVecLin Rᵀ.mulVecLin hrange
    let Q : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.toLinearMap
    let Q' : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hQQ' : Q * Q' = 1 := by
      dsimp only [Q, Q']
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      congr 1
      ext v
      simp
    have hQ'Q : Q' * Q = 1 := by
      dsimp only [Q, Q']
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      congr 1
      ext v
      simp
    refine ⟨Qᵀ, isUnit_iff_exists.mpr ⟨Q'ᵀ, ?_, ?_⟩, fun i j => ?_⟩
    · rw [← Matrix.transpose_mul, hQ'Q, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, hQQ', Matrix.transpose_one]
    · have hPM : (Qᵀ * M) i j = rows i j := by
        have hcol := he (Pi.single i 1)
        have hj := congrFun hcol j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hj
        have hQ : Q *ᵥ Pi.single i 1 = e (Pi.single i 1) :=
          LinearMap.toMatrix'_mulVec e.toLinearMap (Pi.single i 1)
        have htr : Mᵀ * Q = (Qᵀ * M)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hlhs : (Qᵀ * M) i j = (Mᵀ *ᵥ (Q *ᵥ Pi.single i 1)) j := by
          rw [Matrix.mulVec_mulVec, htr, Matrix.mulVec_single_one]
          rfl
        rw [hlhs, hQ, hj]
        rfl
      rw [hPM]
      exact hedge i j

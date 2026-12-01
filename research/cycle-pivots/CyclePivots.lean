import Mathlib

open Matrix Equiv Set Function

namespace CyclePivots

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R]

/-- A principal minor of a permutation matrix is nonzero precisely when its
index set is a union of full cycles. -/
theorem minor_ne_zero_iff (σ : Perm ι) (s : Finset ι) :
    ((σ.permMatrix R).submatrix (Subtype.val : s → ι) Subtype.val).det ≠ 0 ↔
      ∀ i ∈ s, σ i ∈ s := by
  classical
  constructor
  · intro h i hi
    by_contra outside
    apply h
    apply det_eq_zero_of_row_eq_zero (⟨i,hi⟩ : s)
    intro j
    have ne : σ i ≠ j.val := fun e => outside (e ▸ j.property)
    simp [submatrix_apply,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,ne]
  · intro closed
    let g (i : s) : s := ⟨σ i, closed i i.2⟩
    have inj : Injective g := fun a b h => Subtype.ext (σ.injective (congrArg Subtype.val h))
    let τ : Perm s := Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩
    have restrict : (σ.permMatrix R).submatrix (Subtype.val : s → ι) Subtype.val = τ.permMatrix R := by
      ext i j
      by_cases e : σ i.val = j.val
      · have eq : τ i = j := Subtype.ext e
        simp [submatrix_apply,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,e,eq]
      · have ne : τ i ≠ j := fun h => e (congrArg Subtype.val h)
        simp [submatrix_apply,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,e,ne]
    rw [restrict,det_permutation]
    exact (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign τ)).ne_zero

/-- A full-cycle matrix of any size has no nonempty proper principal pivot. -/
theorem no_proper_pivot (σ : Perm ι) (orbit : ∀ i j, ∃ n : ℕ, σ^[n] i = j)
    (s : Finset ι) (nonempty : s.Nonempty) (outside : ∃ j, j ∉ s) :
    ((σ.permMatrix R).submatrix (Subtype.val : s → ι) Subtype.val).det = 0 := by
  by_contra h
  have closed := (minor_ne_zero_iff (R := R) σ s).mp h
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨j,hj⟩ := outside
  obtain ⟨n,hn⟩ := orbit i j
  have stay (m : ℕ) : σ^[m] i ∈ s := by
    induction m with
    | zero => exact hi
    | succ m ih => simpa [Function.iterate_succ_apply'] using closed _ ih
  exact hj (hn ▸ stay n)

/-- Nonzero row weights preserve the criterion over a field. -/
theorem weighted_minor_ne_zero_iff {K : Type*} [Field K] (σ : Perm ι) (w : ι → K)
    (hw : ∀ i, w i ≠ 0) (s : Finset ι) :
    (((diagonal w * σ.permMatrix K).submatrix (Subtype.val : s → ι) Subtype.val).det ≠ 0) ↔
      ∀ i ∈ s, σ i ∈ s := by
  classical
  have factor : (diagonal w * σ.permMatrix K).submatrix (Subtype.val : s → ι) Subtype.val =
      diagonal (fun i : s => w i) * (σ.permMatrix K).submatrix Subtype.val Subtype.val := by
    ext i j
    simp [submatrix_apply,diagonal_mul]
  rw [factor,det_mul,det_diagonal,mul_ne_zero_iff]
  simp [Finset.prod_ne_zero_iff,hw,minor_ne_zero_iff]

#print axioms weighted_minor_ne_zero_iff
#print axioms minor_ne_zero_iff
#print axioms no_proper_pivot
end CyclePivots

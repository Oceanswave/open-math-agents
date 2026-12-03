import OMAStatements.S_mo_469005
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-469005`: Integral closure of the tensor product of rings of integers

Let `A = integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L` and `B = K ⊗[ℚ_[p]] L`.
Since both `integralClosure ℤ_[p] K` and `integralClosure ℤ_[p] L` are integral over `ℤ_[p]`,
every pure tensor `a ⊗ₜ b = includeLeft a * includeRight b` is integral over `ℤ_[p]`, and by
induction on tensors so is every element of `A`.

Endowing `B` with the `A`-algebra structure induced by `integerTensorMap p K L : A →ₐ[ℤ_[p]] B`,
the tower `ℤ_[p] → A → B` satisfies `IsScalarTower ℤ_[p] A B`, so transitivity of integrality
(`isIntegral_trans`) and `IsIntegral.tower_top` show that `z : B` is integral over `A` if and only
if `z` is integral over `ℤ_[p]`. Transporting integrality along the `ℚ_[p]`-algebra equivalence
`e : B ≃ₐ[ℚ_[p]] (∀ i, E i)` (which preserves integrality over `ℤ_[p]` by scalar-tower
compatibility) and noting that in a finite product `∀ i, E i` an element is integral over `ℤ_[p]`
iff each coordinate is (via `Pi.evalAlgHom` in one direction and the product of coordinatewise
monic annihilating polynomials in the other) yields the equivalence.
-/

open scoped TensorProduct

private lemma isIntegral_tensor_of_isIntegral (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra.IsIntegral R A] [Algebra.IsIntegral R B] :
    Algebra.IsIntegral R (A ⊗[R] B) :=
  ⟨fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a b =>
      have hmul : a ⊗ₜ[R] b =
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B) a) *
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul]
      exact ((Algebra.IsIntegral.isIntegral (R := R) a).map
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B))).mul
        ((Algebra.IsIntegral.isIntegral (R := R) b).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)))
    | add x y hx hy => exact hx.add hy⟩

private lemma isIntegral_iff_tower {R A B : Type*} [CommRing R] [CommRing A] [Ring B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.IsIntegral R A]
    (z : B) :
    IsIntegral A z ↔ IsIntegral R z :=
  ⟨fun hz => isIntegral_trans (A := A) z hz, fun hz => hz.tower_top⟩

private lemma isIntegral_iff_of_algHom_integral {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra.IsIntegral R A] (f : A →ₐ[R] B) (z : B) :
    @IsIntegral A B _ _ f.toRingHom.toAlgebra z ↔ IsIntegral R z := by
  have htower : @IsScalarTower R A B _ f.toRingHom.toAlgebra.toSMul _ :=
    @IsScalarTower.mk R A B _ f.toRingHom.toAlgebra.toSMul _ fun r a b => by
      change f (r • a) * b = r • (f a * b)
      rw [map_smul, smul_mul_assoc]
  exact @isIntegral_iff_tower R A B _ _ _ _ _ f.toRingHom.toAlgebra htower _ z

private lemma isIntegral_pi_iff (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (E : ι → Type*) [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)] (w : ∀ i, E i) :
    IsIntegral R w ↔ ∀ i, IsIntegral R (w i) := by
  constructor
  · intro hw i
    exact hw.map (Pi.evalAlgHom R E i)
  · intro hw
    have hw' : ∀ i, ∃ p : Polynomial R,
        p.Monic ∧ Polynomial.eval₂ (algebraMap R (E i)) (w i) p = 0 := hw
    choose P hP using hw'
    refine ⟨∏ i : ι, P i,
      Polynomial.monic_prod_of_monic Finset.univ P (fun i _ => (hP i).1), ?_⟩
    rw [← Polynomial.aeval_def]
    funext i
    have hcomp : Polynomial.aeval w (∏ j : ι, P j) i =
        Polynomial.aeval (w i) (∏ j : ι, P j) :=
      (Polynomial.aeval_algHom_apply (Pi.evalAlgHom R E i) w (∏ j : ι, P j)).symm
    rw [hcomp, map_prod, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Polynomial.aeval_def]
    exact (hP i).2

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e z
  have h1 : @IsIntegral (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L)
      _ _ (OMA.S_mo_469005.integerTensorMap p K L).toRingHom.toAlgebra z ↔ IsIntegral ℤ_[p] z :=
    @isIntegral_iff_of_algHom_integral ℤ_[p]
      (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L)
      _ _ _ _ _
      (isIntegral_tensor_of_isIntegral ℤ_[p] (integralClosure ℤ_[p] K) (integralClosure ℤ_[p] L))
      (OMA.S_mo_469005.integerTensorMap p K L) z
  have h2 : IsIntegral ℤ_[p] z ↔ IsIntegral ℤ_[p] (e z) := by
    refine ⟨fun hz => hz.map e, fun hez => ?_⟩
    have h := hez.map e.symm
    rwa [e.symm_apply_apply] at h
  have h3 : IsIntegral ℤ_[p] (e z) ↔ ∀ i, IsIntegral ℤ_[p] (e z i) :=
    @isIntegral_pi_iff ℤ_[p] _ ι (Fintype.ofFinite ι) E _ _ (e z)
  exact h1.trans (h2.trans h3)

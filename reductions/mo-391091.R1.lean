import OMAStatements.S_mo_391091
import Mathlib

namespace OMA.R_mo_391091_R1
open OMA.S_mo_391091 MvPolynomial Set Filter
open scoped Topology Matrix

/-- Dimension of the image closure is the maximum number of algebraically
independent coordinate polynomials. -/
def H1 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (f : σ → MvPolynomial τ ℂ) (l : ℕ),
    ringKrullDim (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ (Set.range fun t : τ → ℂ => fun i => eval t (f i))) ≤ ((l : ℕ∞) : WithBot ℕ∞) ↔
      ∀ s : Fin (l+1) → σ, ¬ AlgebraicIndependent ℂ (fun j => f (s j))

/-- The characteristic-zero Jacobian criterion for algebraic dependence,
expressed without choosing a field of rational functions. -/
def H2 : Prop := ∀ (τ : Type) [Fintype τ] (m : ℕ) (f : Fin m → MvPolynomial τ ℂ),
    ¬ AlgebraicIndependent ℂ f ↔ ∀ c : Fin m → τ,
      (Matrix.of fun i j => pderiv (c j) (f i)).det = 0

section
set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_391091.main := by
  classical
  let Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

  let action {x y z : ℕ} (A : Mat x) (B : Mat y) (C : Mat z) (v : Tensor x y z) :
      Tensor x y z := fun i => ∑ j : TensorIndex x y z,
        A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2 * v j

  let perturb {n : ℕ} (M : Mat n) (t : ℂ) : Mat n := algebraMap ℂ (Mat n) t + M

  have eventually_unit {n : ℕ} (A : Mat n) :
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsUnit (perturb A t) := by
    have he : ∀ᶠ t in cofinite, t ∉ spectrum ℂ (-A) :=
      (Matrix.finite_spectrum (-A)).compl_mem_cofinite
    filter_upwards [he.filter_mono (nhdsNE_le_cofinite (0 : ℂ))] with t ht
    simpa [perturb] using spectrum.notMem_iff.mp ht

  have action_mem {x y z : ℕ} (A : Mat x) (B : Mat y) (C : Mat z) (v : Tensor x y z) :
      action A B C v ∈ zeroLocus ℂ (vanishingIdeal ℂ (orbit v)) := by
    intro p hp
    let f (t : ℂ) := action (perturb A t) (perturb B t) (perturb C t) v
    have hc : Continuous f := by
      dsimp only [f,action,perturb]
      apply continuous_pi
      intro i
      apply continuous_finsetSum
      intro j _
      fun_prop
    have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), aeval (f t) p = 0 := by
      filter_upwards [eventually_unit A,eventually_unit B,eventually_unit C] with t ha hb hc'
      exact hp _ ⟨ha.unit,hb.unit,hc'.unit,fun _ => rfl⟩
    have hcont : Continuous (fun t => aeval (f t) p) := by
      simpa only [MvPolynomial.aeval_eq_eval,Function.comp_def] using p.continuous_eval.comp hc
    have eq := tendsto_nhds_unique
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] (0:ℂ)) (𝓝 (aeval (f 0) p)))
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
    simpa [f,perturb] using eq

  let project {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) : Tensor x y z :=
    fun i => if i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c then v i else 0

  let rectOrbit {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) : Set (Tensor x y z) :=
    {w | ∃ A B C, w = project a b c (action A B C v)}

  have subspace_project {x y z : ℕ} (a b c : ℕ) (w : Tensor x y z) :
      project a b c w ∈ tensorSubspace a b c := by
    intro i hi
    dsimp only [project]
    exact if_neg (by omega)

  have project_fixed {x y z : ℕ} {a b c : ℕ} {w : Tensor x y z}
      (hw : w ∈ tensorSubspace a b c) : project a b c w = w := by
    funext i
    dsimp only [project]
    split_ifs with h
    · rfl
    · exact (hw i (by omega)).symm

  let cut {n : ℕ} (k : ℕ) (A : Mat n) : Mat n :=
    fun i j => if i.val < k then A i j else 0

  have project_action {x y z : ℕ} (a b c : ℕ) (A : Mat x) (B : Mat y) (C : Mat z)
      (v : Tensor x y z) :
      project a b c (action A B C v) = action (cut a A) (cut b B) (cut c C) v := by
    funext i
    by_cases ha : i.1.val < a <;> by_cases hb : i.2.1.val < b <;> by_cases hc : i.2.2.val < c <;>
      simp [project,action,cut,ha,hb,hc]

  let projectedPoly {x y z : ℕ} (a b c : ℕ)
      (p : MvPolynomial (TensorIndex x y z) ℂ) :=
    bind₁ (fun i : TensorIndex x y z => if i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c then X i else 0) p

  have eval_projected {x y z : ℕ} (a b c : ℕ) (p : MvPolynomial (TensorIndex x y z) ℂ)
      (w : Tensor x y z) : aeval w (projectedPoly a b c p) = aeval (project a b c w) p := by
    dsimp only [projectedPoly]
    rw [aeval_bind₁]
    congr 2
    funext i
    by_cases h : i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c <;> simp [project,h]

  have parametrization {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) :
      vanishingIdeal ℂ (zeroLocus ℂ (vanishingIdeal ℂ (orbit v)) ∩ tensorSubspace a b c) =
      vanishingIdeal ℂ (rectOrbit a b c v) := by
    ext p
    constructor
    · intro h w hw
      obtain ⟨A,B,C,rfl⟩ := hw
      apply h
      exact ⟨project_action a b c A B C v ▸ action_mem _ _ _ _,subspace_project _ _ _ _⟩
    · intro h w hw
      have hp : projectedPoly a b c p ∈ vanishingIdeal ℂ (orbit v) := by
        intro u hu
        obtain ⟨A,B,C,eq⟩ := hu
        rw [eval_projected]
        apply h
        exact ⟨A,B,C,congrArg (project a b c) (funext eq)⟩
      have he := hw.1 _ hp
      rwa [eval_projected,project_fixed hw.2] at he

  let polyImage {σ τ : Type} (F : σ → MvPolynomial τ ℂ) : Set (σ → ℂ) :=
    Set.range fun t : τ → ℂ => fun i => eval t (F i)

  let Par (x y z : ℕ) : Type := ((Fin x × Fin x) ⊕ (Fin y × Fin y) ⊕ (Fin z × Fin z))

  let encode {x y z : ℕ} (A : Mat x) (B : Mat y) (C : Mat z) : Par x y z → ℂ :=
    Sum.elim (Function.uncurry A) (Sum.elim (Function.uncurry B) (Function.uncurry C))

  let polys {x y z : ℕ} (a b c : ℕ) (i : TensorIndex x y z) :
      MvPolynomial (Par x y z) (MvPolynomial (TensorIndex x y z) ℂ) :=
    if i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c then
      ∑ j : TensorIndex x y z, X (.inl (i.1,j.1)) * X (.inr (.inl (i.2.1,j.2.1))) *
        X (.inr (.inr (i.2.2,j.2.2))) * MvPolynomial.C (X j)
    else 0


  have eval_polys {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z)
      (t : Par x y z → ℂ) (i : TensorIndex x y z) :
      eval t (MvPolynomial.map (eval v) (polys a b c i)) =
      project a b c (action (fun i j => t (.inl (i,j))) (fun i j => t (.inr (.inl (i,j))))
        (fun i j => t (.inr (.inr (i,j)))) v) i := by
    by_cases h : i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c <;>
      simp [polys,project,action,h]

  have image_polys {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) :
      rectOrbit a b c v = polyImage (fun i => MvPolynomial.map (eval v) (polys a b c i)) := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨A,B,C,h⟩
      refine ⟨encode A B C, ?_⟩
      rw [h]
      funext i
      exact eval_polys a b c v (encode A B C) i
    · rintro ⟨t,h⟩
      refine ⟨(fun i j => t (.inl (i,j))), (fun i j => t (.inr (.inl (i,j)))),
        (fun i j => t (.inr (.inr (i,j)))), ?_⟩
      rw [← h]
      exact funext (eval_polys a b c v t)

  let minor {σ τ ι : Type} {m : ℕ} (F : σ → MvPolynomial τ (MvPolynomial ι ℂ))
      (s : Fin m → σ) (c : Fin m → τ) : MvPolynomial τ (MvPolynomial ι ℂ) :=
    (Matrix.of fun i j => pderiv (c j) (F (s i))).det

  have eval_minor {σ τ ι : Type} {m : ℕ} (F : σ → MvPolynomial τ (MvPolynomial ι ℂ))
      (s : Fin m → σ) (c : Fin m → τ) (v : ι → ℂ) :
      MvPolynomial.map (eval v) (minor F s c) =
        (Matrix.of fun i j => pderiv (c j) (MvPolynomial.map (eval v) (F (s i)))).det := by
    dsimp only [minor]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]

  have closed_minors {σ τ ι : Type} (F : σ → MvPolynomial τ (MvPolynomial ι ℂ)) (m : ℕ) :
      ∃ I : Ideal (MvPolynomial ι ℂ), zeroLocus ℂ I = {v : ι → ℂ | ∀ (s : Fin m → σ) (c : Fin m → τ),
        (Matrix.of fun i j => pderiv (c j) (MvPolynomial.map (eval v) (F (s i)))).det = 0} := by
    let U : Set (MvPolynomial ι ℂ) := {p | ∃ (s : Fin m → σ) (c : Fin m → τ) (d : τ →₀ ℕ),
      p = coeff d (minor F s c)}
    refine ⟨Ideal.span U,?_⟩
    rw [zeroLocus_span]
    ext v
    change (∀ p ∈ U, aeval v p = 0) ↔ _
    constructor
    · intro h s c
      rw [← eval_minor]
      ext d
      simpa only [coeff_map,coeff_zero,aeval_eq_eval] using h _ ⟨s,c,d,rfl⟩
    · rintro h _ ⟨s,c,d,rfl⟩
      have eq := h s c
      rw [← eval_minor] at eq
      simpa only [coeff_map,coeff_zero,aeval_eq_eval] using congrArg (coeff d) eq

  intro hdim hjac x y z a b c l _ _ _
  obtain ⟨I,hI⟩ := closed_minors (polys (x := x) (y := y) (z := z) a b c) (l+1)
  refine ⟨I,hI.trans ?_⟩
  ext v
  let f := fun i => MvPolynomial.map (eval v) (polys a b c i)
  have he := (parametrization a b c v).trans (congrArg (vanishingIdeal ℂ) (image_polys a b c v))
  have hd := congrArg (fun J : Ideal (MvPolynomial (TensorIndex x y z) ℂ) =>
    ringKrullDim (MvPolynomial (TensorIndex x y z) ℂ ⧸ J)) he
  change (∀ (s : Fin (l+1) → _) (j : Fin (l+1) → _),
    (Matrix.of fun i k => pderiv (j k) (f (s i))).det = 0) ↔ ringKrullDim _ ≤ _
  rw [hd,hdim _ _ f l]
  exact forall_congr' fun s => (hjac _ _ (fun i => f (s i))).symm

end
end OMA.R_mo_391091_R1

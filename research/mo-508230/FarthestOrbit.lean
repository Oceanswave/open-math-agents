import Mathlib

/-! Dense orbits for a symmetric farthest-point relation on a perfect space. -/
namespace FarthestOrbit
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [T1Space X] [∀ x : X, NeBot (𝓝[≠] x)]

theorem dense_tail {u : ℕ → X} (hd : DenseRange u) (n : ℕ) :
    Dense (u '' Ici n) := by
  apply (hd.sdiff_finite ((finite_Iio n).image u)).mono
  rintro x ⟨⟨j,rfl⟩,hne⟩
  refine ⟨j,?_,rfl⟩
  by_contra! h
  exact hne ⟨j,by simpa using h,rfl⟩

/-- A continuous observable that increases along a dense orbit must be constant. -/
theorem constant_of_monotone {u : ℕ → X} (hd : DenseRange u) {r : X → ENNReal}
    (hc : Continuous r) (hm : Monotone (r ∘ u)) : ∀ x, r x = r (u 0) := by
  have lower (n : ℕ) (x : X) : r (u n) ≤ r x := by
    have hsub : u '' Ici n ⊆ r ⁻¹' Ici (r (u n)) := by
      rintro _ ⟨k,hk,rfl⟩
      exact hm hk
    exact closure_minimal hsub (isClosed_Ici.preimage hc) (dense_tail hd n x)
  have upper : range u ⊆ r ⁻¹' Iic (r (u 0)) := by
    rintro _ ⟨n,rfl⟩
    exact lower n (u 0)
  exact fun x ↦ le_antisymm (closure_minimal upper (isClosed_Iic.preimage hc) (hd x)) (lower 0 x)

/-- The only surface-specific input here is uniqueness of a maximizer when
eccentricity is constant. All other steps are topological or order-theoretic. -/
theorem no_dense_farthest_orbit (d : X → X → ENNReal) (r : X → ENNReal)
    (hc : Continuous r) (hs : ∀ x y, d x y = d y x) (bound : ∀ x y, d x y ≤ r x)
    (uniq : (∃ D, ∀ x, r x = D) → ∀ x y z, d x y = r x → d x z = r x → y = z)
    (many : ∀ x y : X, ∃ z : X, z ≠ x ∧ z ≠ y) (u : ℕ → X)
    (far : ∀ n, d (u n) (u (n+1)) = r (u n)) : ¬ DenseRange u := by
  intro hd
  have hm : Monotone (r ∘ u) := monotone_nat_of_le_succ (fun n ↦ by
    change r (u n) ≤ r (u (n+1))
    rw [← far n,hs]
    apply bound)
  have hconst := constant_of_monotone hd hc hm
  have two (n : ℕ) : u (n+2) = u n := by
    apply uniq ⟨_,hconst⟩ (u (n+1)) _ _ (far (n+1))
    rw [hs,far,hconst (u n),hconst (u (n+1))]
  let pair : Set X := {u 0, u 1}
  have hp (n : ℕ) : u n ∈ pair := by
    induction n using Nat.twoStepInduction with
    | zero => simp [pair]
    | one => simp [pair]
    | more n h₁ _ => rw [two]; exact h₁
  obtain ⟨z,h0,h1⟩ := many (u 0) (u 1)
  have hz := closure_minimal (Set.range_subset_iff.mpr hp)
    (show IsClosed pair from (finite_singleton (u 1)).insert (u 0) |>.isClosed) (hd z)
  simp [pair,h0,h1] at hz

end FarthestOrbit
#print axioms FarthestOrbit.no_dense_farthest_orbit

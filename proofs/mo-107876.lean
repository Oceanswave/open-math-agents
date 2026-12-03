import OMAStatements.S_mo_107876
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-107876`: take `G` to be the unit circle `Circle` equipped with the discrete
topology, acting on `X = Circle` (with its standard compact metric topology) by left
multiplication. As a discrete group, `G` is a locally compact topological group, and the action is
continuous, faithful, and isometric (hence distal). In a discrete space every compact set is
finite, so a `σ`-compact discrete space must be countable, contradicting the uncountability of
`Circle` (witnessed by the injection `t ↦ Circle.exp (Real.arctan t)` from `ℝ` into `Circle`).
-/

open Topology

private structure DiscreteCircle : Type where
  val : Circle

private lemma DiscreteCircle.ext {a b : DiscreteCircle} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

private noncomputable instance : Group DiscreteCircle where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := DiscreteCircle.ext (mul_assoc _ _ _)
  one_mul a := DiscreteCircle.ext (one_mul _)
  mul_one a := DiscreteCircle.ext (mul_one _)
  inv_mul_cancel a := DiscreteCircle.ext (inv_mul_cancel _)

private instance : TopologicalSpace DiscreteCircle := ⊥

private instance : DiscreteTopology DiscreteCircle := ⟨rfl⟩

private noncomputable instance : MulAction DiscreteCircle Circle where
  smul g x := g.val * x
  one_smul x := one_mul x
  mul_smul g₁ g₂ x := mul_assoc g₁.val g₂.val x

private lemma exp_arctan_injective :
    Function.Injective (fun t : ℝ => Circle.exp (Real.arctan t)) := by
  intro s t hst
  have hcoe : Complex.exp ((Real.arctan s : ℂ) * Complex.I) =
      Complex.exp ((Real.arctan t : ℂ) * Complex.I) := by
    have h1 := congrArg (fun z : Circle => (z : ℂ)) hst
    simpa only [Circle.coe_exp] using h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcoe
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero,
    mul_one] at him
  have hs1 : -(Real.pi / 2) < Real.arctan s := Real.neg_pi_div_two_lt_arctan s
  have hs2 : Real.arctan s < Real.pi / 2 := Real.arctan_lt_pi_div_two s
  have ht1 : -(Real.pi / 2) < Real.arctan t := Real.neg_pi_div_two_lt_arctan t
  have ht2 : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ (-1) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hk_le (by linarith)
      linarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have hmul : (1 : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hk_ge (by linarith)
      linarith
  rw [hk0] at him
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact Real.arctan_injective him

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  have htg : IsTopologicalGroup DiscreteCircle :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hlc : LocallyCompactSpace DiscreteCircle :=
    { local_compact_nhds := fun x n hn =>
        ⟨{x}, by rw [nhds_discrete]; exact Filter.mem_pure.mpr (Set.mem_singleton x),
          Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩ }
  have hcsmul : ContinuousSMul DiscreteCircle Circle :=
    { continuous_smul := continuous_prod_of_discrete_left.mpr fun g => continuous_const_mul g.val }
  have hfaith : FaithfulSMul DiscreteCircle Circle :=
    { eq_of_smul_eq_smul := fun {g₁ g₂} hact => by
        apply DiscreteCircle.ext
        have h1 : g₁.val * 1 = g₂.val * 1 := hact 1
        simpa using h1 }
  have hdistal : ∀ x y : Circle, x ≠ y →
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : DiscreteCircle, ε ≤ dist (g • x) (g • y) := by
    intro x y hxy
    refine ⟨dist x y, dist_pos.mpr hxy, fun g => ?_⟩
    have heq : dist (g • x) (g • y) = dist x y := by
      change dist ((g.val * x : Circle) : ℂ) ((g.val * y : Circle) : ℂ) = dist (x : ℂ) (y : ℂ)
      rw [dist_eq_norm, dist_eq_norm, Circle.coe_mul, Circle.coe_mul, ← mul_sub,
        norm_mul, Circle.norm_coe, one_mul]
    exact heq.ge
  have hσ : SigmaCompactSpace DiscreteCircle :=
    h DiscreteCircle Circle inferInstance inferInstance inferInstance inferInstance
      htg hlc ⟨1⟩ inferInstance hcsmul hfaith hdistal
  obtain ⟨K, hK_comp, hK_univ⟩ := hσ.exists_compact_covering
  have hcount_G : Countable DiscreteCircle :=
    Set.countable_univ_iff.mp (by
      rw [← hK_univ]
      exact Set.countable_iUnion fun n => (hK_comp n).finite_of_discrete.countable)
  have hcount_real : Countable ℝ :=
    @Function.Injective.countable ℝ DiscreteCircle hcount_G
      (fun t => ⟨Circle.exp (Real.arctan t)⟩)
      (fun s t hst => exp_arctan_injective (congrArg DiscreteCircle.val hst))
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcount_real)

import OMAStatements.S_mo_438502
import Mathlib

/-!
# Proof of MO 438502: no 3-braid `c` makes both `c` and `c * s₁ s₂⁻¹ s₁ s₂⁻¹ s₁` trivial closures

We use two homomorphisms out of `B3`:
1. The exponent sum `deg : B3 → ℤ` (`s₁, s₂ ↦ 1`), which is conjugacy-invariant and sends
   `b = s₁ s₂⁻¹ s₁ s₂⁻¹ s₁` to `1`. This eliminates `a = s₁ s₂` and pairs each conjugacy
   representative `a` of `c` with the allowable representatives `a'` of `c * b`.
2. The `SL(2, ℤ)` representation `rep : B3 →* SL(2, ℤ)` sending `s₁ ↦ !![1, 1; 0, 1]` and
   `s₂ ↦ !![1, 0; -1, 1]`, under which `b ↦ !![5, 8; 3, 5]`. For any `G ∈ SL(2, ℤ)` with bottom
   row `(r, s)` and `u, v ∈ {1, -1}`,
   `tr (!![1, u; 0, 1] * G * !![5, v * 8; v * 3, 5] * G⁻¹) = 10 + u * v * (3 s² - 8 r²)`.
   Applying this to `c * b` (when `c ~ s₁^{±1}`) or symmetrically to `c = (c * b) * b⁻¹` (when
   `c * b ~ s₁^{±1}`), every remaining pair reduces to `3 s² - 8 r² = -9` (impossible mod 8),
   `8 r² - 3 s² = -8` (impossible mod 3), or `8 r² - 3 s² = -7` (impossible mod 8).
-/

-- Credit: @Oceanswave

open OMA.S_mo_438502

private abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ
private abbrev M2Z := Matrix (Fin 2) (Fin 2) ℤ

private def expSum : B3 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rw [rels, Set.mem_singleton_iff] at hr
    subst hr
    simp [map_mul, map_inv])

private def deg (x : B3) : ℤ := Multiplicative.toAdd (expSum x)

private lemma deg_mul (x y : B3) : deg (x * y) = deg x + deg y := by
  simp [deg, toAdd_mul]

private lemma deg_inv (x : B3) : deg x⁻¹ = -deg x := by
  simp [deg, toAdd_inv]

private lemma deg_one : deg 1 = 0 := by
  simp [deg, toAdd_one]

private lemma deg_s1 : deg s1 = 1 := by
  change Multiplicative.toAdd (expSum (PresentedGroup.of 0)) = 1
  simp [expSum, PresentedGroup.toGroup.of]

private lemma deg_s2 : deg s2 = 1 := by
  change Multiplicative.toAdd (expSum (PresentedGroup.of 1)) = 1
  simp [expSum, PresentedGroup.toGroup.of]

private lemma deg_conj (g a : B3) : deg (g * a * g⁻¹) = deg a := by
  rw [deg_mul, deg_mul, deg_inv]
  ring

private def A1 : SL2Z :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def A2 : SL2Z :=
  ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

private def rep : B3 →* SL2Z :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then A1 else A2) (by
    intro r hr
    rw [rels, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [mul_inv_eq_one]
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    change !![(1 : ℤ), 1; 0, 1] * !![1, 0; -1, 1] * !![1, 1; 0, 1] =
      !![1, 0; -1, 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num)

private lemma rep_s1 : (rep s1 : M2Z) = !![1, 1; 0, 1] := by
  change (rep (PresentedGroup.of 0) : M2Z) = !![1, 1; 0, 1]
  simp [rep, PresentedGroup.toGroup.of, A1]

private lemma rep_s2 : (rep s2 : M2Z) = !![1, 0; -1, 1] := by
  change (rep (PresentedGroup.of 1) : M2Z) = !![1, 0; -1, 1]
  simp [rep, PresentedGroup.toGroup.of, show (1 : Fin 2) ≠ 0 by decide, A2]

private lemma rep_s1_inv : (rep s1⁻¹ : M2Z) = !![1, -1; 0, 1] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, rep_s1, Matrix.adjugate_fin_two_of]
  simp

private lemma rep_s2_inv : (rep s2⁻¹ : M2Z) = !![1, 0; 1, 1] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, rep_s2, Matrix.adjugate_fin_two_of]
  simp

private lemma rep_b : (rep (s1 * s2⁻¹ * s1 * s2⁻¹ * s1) : M2Z) = !![5, 8; 3, 5] := by
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1, rep_s2_inv]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two,
    ← Matrix.ext_iff]
  simp

private lemma rep_b_inv : (rep (s1 * s2⁻¹ * s1 * s2⁻¹ * s1)⁻¹ : M2Z) = !![5, -8; -3, 5] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, rep_b, Matrix.adjugate_fin_two_of]

private def tr (x : B3) : ℤ := Matrix.trace (rep x : M2Z)

private lemma tr_conj (g a : B3) : tr (g * a * g⁻¹) = tr a := by
  simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    ← map_mul, inv_mul_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

private lemma tr_unipotent_conj (u v : ℤ) (G : SL2Z) :
    Matrix.trace (!![1, u; 0, 1] *
      ((G : M2Z) * !![5, v * 8; v * 3, 5] * ((G⁻¹ : SL2Z) : M2Z))) =
      10 + u * v * (3 * (G : M2Z) 1 1 ^ 2 - 8 * (G : M2Z) 1 0 ^ 2) := by
  have hdet : (G : M2Z) 0 0 * (G : M2Z) 1 1 - (G : M2Z) 0 1 * (G : M2Z) 1 0 = 1 := by
    have h := G.prop
    rw [Matrix.det_fin_two] at h
    exact h
  set p := (G : M2Z) 0 0
  set q := (G : M2Z) 0 1
  set r := (G : M2Z) 1 0
  set s := (G : M2Z) 1 1
  have hG : (G : M2Z) = !![p, q; r, s] := Matrix.eta_fin_two _
  rw [Matrix.SpecialLinearGroup.coe_inv, hG, Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination 10 * hdet

private lemma no_sol_1 (r s : ℤ) (h : 3 * s ^ 2 - 8 * r ^ 2 = -9) : False := by
  have hz := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at hz
  rw [show (8 : ZMod 8) = 0 by decide, zero_mul, sub_zero] at hz
  obtain ⟨x, hx⟩ : ∃ x : ZMod 8, x = (s : ZMod 8) := ⟨_, rfl⟩
  rw [← hx] at hz
  fin_cases x <;> exact absurd hz (by decide)

private lemma no_sol_2 (r s : ℤ) (h : 8 * r ^ 2 - 3 * s ^ 2 = -8) : False := by
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, sub_zero] at hz
  obtain ⟨x, hx⟩ : ∃ x : ZMod 3, x = (r : ZMod 3) := ⟨_, rfl⟩
  rw [← hx] at hz
  fin_cases x <;> exact absurd hz (by decide)

private lemma no_sol_3 (r s : ℤ) (h : 8 * r ^ 2 - 3 * s ^ 2 = -7) : False := by
  have hz := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at hz
  rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_sub] at hz
  obtain ⟨x, hx⟩ : ∃ x : ZMod 8, x = (s : ZMod 8) := ⟨_, rfl⟩
  rw [← hx] at hz
  fin_cases x <;> exact absurd hz (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_438502.main := by
  rintro ⟨c, ⟨g, a, ha, rfl⟩, ⟨h, a', ha', hcb⟩⟩
  set b : B3 := s1 * s2⁻¹ * s1 * s2⁻¹ * s1
  have hrep_b : (rep b : M2Z) = !![5, 8; 3, 5] := rep_b
  have hrep_bi : (rep b⁻¹ : M2Z) = !![5, -8; -3, 5] := rep_b_inv
  have hdeg_b : deg b = 1 := by
    simp only [b, deg_mul, deg_inv, deg_s1, deg_s2]
    norm_num
  have hdeg_eq : deg a + 1 = deg a' := by
    have h1 := congrArg deg hcb
    rw [deg_mul, deg_conj, deg_conj, hdeg_b] at h1
    exact h1
  have htr_fwd : tr (a * (g⁻¹ * b * g)) = tr a' := by
    have heq : g * (a * (g⁻¹ * b * g)) * g⁻¹ = h * a' * h⁻¹ := by
      calc g * (a * (g⁻¹ * b * g)) * g⁻¹ = g * a * g⁻¹ * b := by group
        _ = h * a' * h⁻¹ := hcb
    calc tr (a * (g⁻¹ * b * g)) = tr (g * (a * (g⁻¹ * b * g)) * g⁻¹) := (tr_conj g _).symm
      _ = tr (h * a' * h⁻¹) := congrArg tr heq
      _ = tr a' := tr_conj h a'
  have htr_bwd : tr (a' * (h⁻¹ * b⁻¹ * h)) = tr a := by
    have heq : h * (a' * (h⁻¹ * b⁻¹ * h)) * h⁻¹ = g * a * g⁻¹ := by
      calc h * (a' * (h⁻¹ * b⁻¹ * h)) * h⁻¹ = h * a' * h⁻¹ * b⁻¹ := by group
        _ = g * a * g⁻¹ * b * b⁻¹ := by rw [← hcb]
        _ = g * a * g⁻¹ := by group
    calc tr (a' * (h⁻¹ * b⁻¹ * h)) = tr (h * (a' * (h⁻¹ * b⁻¹ * h)) * h⁻¹) := (tr_conj h _).symm
      _ = tr (g * a * g⁻¹) := congrArg tr heq
      _ = tr a := tr_conj g a
  have htr_1 : tr 1 = 2 := by
    simp [tr, Matrix.one_fin_two, Matrix.trace_fin_two_of]
  have htr_s1 : tr s1 = 2 := by
    simp [tr, rep_s1, Matrix.trace_fin_two_of]
  have htr_s1s2 : tr (s1 * s2) = 1 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1, rep_s2]
    rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    norm_num
  have htr_s1is2i : tr (s1⁻¹ * s2⁻¹) = 1 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1_inv, rep_s2_inv]
    rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    norm_num
  have htr_s1s2i : tr (s1 * s2⁻¹) = 3 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1, rep_s2_inv]
    rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    norm_num
  have htr_b_conj : tr (g⁻¹ * b * g) = 10 := by
    have hb10 : tr b = 10 := by simp [tr, hrep_b, Matrix.trace_fin_two_of]
    simpa [inv_inv] using (tr_conj g⁻¹ b).trans hb10
  have hmat_pos : !![(5 : ℤ), 1 * 8; 1 * 3, 5] = !![(5 : ℤ), 8; 3, 5] := by
    simp only [one_mul]
  have hmat_neg : !![(5 : ℤ), (-1) * 8; (-1) * 3, 5] = !![(5 : ℤ), -8; -3, 5] := by
    simp only [neg_one_mul]
  have hinv_g : (rep g : M2Z) = (((rep g⁻¹)⁻¹ : SL2Z) : M2Z) :=
    congrArg (fun x : SL2Z => (x : M2Z)) (by rw [← map_inv, inv_inv])
  have hinv_h : (rep h : M2Z) = (((rep h⁻¹)⁻¹ : SL2Z) : M2Z) :=
    congrArg (fun x : SL2Z => (x : M2Z)) (by rw [← map_inv, inv_inv])
  have hfwd_s1 : tr (s1 * (g⁻¹ * b * g)) =
      10 + 3 * (rep g⁻¹ : M2Z) 1 1 ^ 2 - 8 * (rep g⁻¹ : M2Z) 1 0 ^ 2 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1, hrep_b]
    rw [hinv_g, ← hmat_pos, tr_unipotent_conj 1 1 (rep g⁻¹)]
    ring
  have hfwd_s1i : tr (s1⁻¹ * (g⁻¹ * b * g)) =
      10 + 8 * (rep g⁻¹ : M2Z) 1 0 ^ 2 - 3 * (rep g⁻¹ : M2Z) 1 1 ^ 2 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1_inv, hrep_b]
    rw [hinv_g, ← hmat_pos, tr_unipotent_conj (-1) 1 (rep g⁻¹)]
    ring
  have hbwd_s1 : tr (s1 * (h⁻¹ * b⁻¹ * h)) =
      10 + 8 * (rep h⁻¹ : M2Z) 1 0 ^ 2 - 3 * (rep h⁻¹ : M2Z) 1 1 ^ 2 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1, hrep_bi]
    rw [hinv_h, ← hmat_neg, tr_unipotent_conj 1 (-1) (rep h⁻¹)]
    ring
  have hbwd_s1i : tr (s1⁻¹ * (h⁻¹ * b⁻¹ * h)) =
      10 + 3 * (rep h⁻¹ : M2Z) 1 1 ^ 2 - 8 * (rep h⁻¹ : M2Z) 1 0 ^ 2 := by
    simp only [tr, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_s1_inv, hrep_bi]
    rw [hinv_h, ← hmat_neg, tr_unipotent_conj (-1) (-1) (rep h⁻¹)]
    ring
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [deg_one, deg_mul, deg_inv, deg_s1, deg_s2] at hdeg_eq <;>
    try omega
  · rw [one_mul, htr_b_conj, htr_s1] at htr_fwd
    omega
  · rw [hfwd_s1, htr_s1s2] at htr_fwd
    exact no_sol_1 ((rep g⁻¹ : M2Z) 1 0) ((rep g⁻¹ : M2Z) 1 1) (by linarith)
  · rw [hfwd_s1i, htr_1] at htr_fwd
    exact no_sol_2 ((rep g⁻¹ : M2Z) 1 0) ((rep g⁻¹ : M2Z) 1 1) (by linarith)
  · rw [hfwd_s1i, htr_s1s2i] at htr_fwd
    exact no_sol_3 ((rep g⁻¹ : M2Z) 1 0) ((rep g⁻¹ : M2Z) 1 1) (by linarith)
  · rw [hbwd_s1i, htr_s1is2i] at htr_bwd
    exact no_sol_1 ((rep h⁻¹ : M2Z) 1 0) ((rep h⁻¹ : M2Z) 1 1) (by linarith)
  · rw [hbwd_s1, htr_s1s2i] at htr_bwd
    exact no_sol_3 ((rep h⁻¹ : M2Z) 1 0) ((rep h⁻¹ : M2Z) 1 1) (by linarith)

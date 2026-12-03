import OMAStatements.S_mo_47849
import Mathlib

-- Credit: @Oceanswave
/-! We refute the discrete gradient ascent cycle conjecture on `[0, 2]²` using the tilted strictly
concave quadratic `f(x, y) = -((x - 2y)² + (y - 1/2)²)`. It has a unique global maximum at
`m = (1, 1/2) ∈ (0, 2)²`, is smooth with nonvanishing derivative away from `m`, and has strictly
convex superlevel sets. Starting at `(1, 1) → (2, 1)`, the ascent rule with strictly highest
next neighbor follows the 6-cycle `(2, 1) → (2, 0) → (1, 0) → (0, 0) → (0, 1) → (1, 1) → (2, 1)`,
whose visited points include both `(0, 0)` and `(2, 0)` and therefore cannot form any `1 × 1`
lattice square. -/

namespace OMA.RefutB44_mo_47849

private noncomputable def f (q : ℝ × ℝ) : ℝ :=
  -((q.1 - 2 * q.2) ^ 2 + (q.2 - 1 / 2) ^ 2)

private noncomputable def m : ℝ × ℝ := (1, 1 / 2)

private lemma f_max (q : ℝ × ℝ) (hq : q ≠ m) : f q < f m := by
  have hfm : f m = 0 := by
    simp only [f, m]
    norm_num
  rw [hfm]
  have hpos : 0 < (q.1 - 2 * q.2) ^ 2 + (q.2 - 1 / 2) ^ 2 := by
    by_contra hle
    have h1 : 0 ≤ (q.1 - 2 * q.2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (q.2 - 1 / 2) ^ 2 := sq_nonneg _
    have hs1 : (q.1 - 2 * q.2) ^ 2 = 0 := by linarith
    have hs2 : (q.2 - 1 / 2) ^ 2 = 0 := by linarith
    have hq2 : q.2 = 1 / 2 := by
      have := sq_eq_zero_iff.mp hs2
      linarith
    have hq1 : q.1 = 1 := by
      have := sq_eq_zero_iff.mp hs1
      linarith
    exact hq (Prod.ext hq1 hq2)
  simp only [f]
  linarith

private lemma hasFDerivAt_f (q : ℝ × ℝ) :
    HasFDerivAt f
      ((-2 * (q.1 - 2 * q.2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (-2 * (q.2 - 1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 2 * p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul 2)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 - 1 / 2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - (0 : ℝ × ℝ →L[ℝ] ℝ)) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).sub (hasFDerivAt_const (1 / 2 : ℝ) q)
  refine (((h1.pow 2).add (h2.pow 2)).neg).congr_fderiv ?_
  refine DFunLike.ext _ _ fun v => ?_
  simp only [neg_apply, add_apply, smul_apply, sub_apply, zero_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hsub : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub, pow_one, pow_one]
  ring

private lemma differentiable_f : Differentiable ℝ f :=
  fun q => (hasFDerivAt_f q).differentiableAt

private lemma fderiv_f_ne_zero (q : ℝ × ℝ) (hq : q ≠ m) : fderiv ℝ f q ≠ 0 := by
  intro hzero
  have hL := (hasFDerivAt_f q).fderiv
  rw [hzero] at hL
  have hv1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hL.symm
  have hv2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (2, 1)) hL.symm
  simp only [add_apply, smul_apply, sub_apply, zero_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hv1 hv2
  have hq2 : q.2 = 1 / 2 := by linarith
  have hq1 : q.1 = 1 := by linarith
  exact hq (Prod.ext hq1 hq2)

private lemma strictConvex_superlevel (c : ℝ) :
    StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q} := by
  rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy a b ha hb hab
  have hlt : c < f (a • (x1, x2) + b • (y1, y2)) := by
    have hx' : c ≤ f (x1, x2) := hx
    have hy' : c ≤ f (y1, y2) := hy
    have hdiff : 0 < (x1 - y1 - 2 * (x2 - y2)) ^ 2 + (x2 - y2) ^ 2 := by
      by_contra hle
      have hsq1 : 0 ≤ (x1 - y1 - 2 * (x2 - y2)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (x2 - y2) ^ 2 := sq_nonneg _
      have hs1 : (x1 - y1 - 2 * (x2 - y2)) ^ 2 = 0 := by linarith
      have hs2 : (x2 - y2) ^ 2 = 0 := by linarith
      have he2 : x2 = y2 := by
        have := sq_eq_zero_iff.mp hs2
        linarith
      have he1 : x1 = y1 := by
        have := sq_eq_zero_iff.mp hs1
        linarith
      exact hxy (Prod.ext he1 he2)
    have hgap : f (a • (x1, x2) + b • (y1, y2)) - (a * f (x1, x2) + b * f (y1, y2)) =
        a * b * ((x1 - y1 - 2 * (x2 - y2)) ^ 2 + (x2 - y2) ^ 2) := by
      change -(((a * x1 + b * y1) - 2 * (a * x2 + b * y2)) ^ 2 +
          ((a * x2 + b * y2) - 1 / 2) ^ 2) -
          (a * -((x1 - 2 * x2) ^ 2 + (x2 - 1 / 2) ^ 2) +
            b * -((y1 - 2 * y2) ^ 2 + (y2 - 1 / 2) ^ 2)) =
        a * b * ((x1 - y1 - 2 * (x2 - y2)) ^ 2 + (x2 - y2) ^ 2)
      have hb1 : b = 1 - a := by linarith
      rw [hb1]
      ring
    have hab_pos : 0 < a * b := mul_pos ha hb
    have hcomb : c ≤ a * f (x1, x2) + b * f (y1, y2) := by
      have h1 : a * c ≤ a * f (x1, x2) := mul_le_mul_of_nonneg_left hx' ha.le
      have h2 : b * c ≤ b * f (y1, y2) := mul_le_mul_of_nonneg_left hy' hb.le
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    have hpos : 0 < a * b * ((x1 - y1 - 2 * (x2 - y2)) ^ 2 + (x2 - y2) ^ 2) :=
      mul_pos hab_pos hdiff
    linarith
  rw [mem_interior]
  exact ⟨{r : ℝ × ℝ | c < f r}, fun _ hr => Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hr)),
    isOpen_lt continuous_const differentiable_f.continuous, hlt⟩

private def pt : ℕ → ℤ × ℤ
  | 0 => (2, 1)
  | 1 => (2, 0)
  | 2 => (1, 0)
  | 3 => (0, 0)
  | 4 => (0, 1)
  | _ => (1, 1)

private def w (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (pt ((k + 5) % 6), pt (k % 6))

private lemma f_toR_lt {p q : ℤ × ℤ}
    (h : (4 * (q.1 - 2 * q.2) ^ 2 + (2 * q.2 - 1) ^ 2 : ℤ) <
      4 * (p.1 - 2 * p.2) ^ 2 + (2 * p.2 - 1) ^ 2) :
    f (OMA.S_mo_47849.toR p) < f (OMA.S_mo_47849.toR q) := by
  have hR : 4 * ((q.1 : ℝ) - 2 * (q.2 : ℝ)) ^ 2 + (2 * (q.2 : ℝ) - 1) ^ 2 <
      4 * ((p.1 : ℝ) - 2 * (p.2 : ℝ)) ^ 2 + (2 * (p.2 : ℝ) - 1) ^ 2 := by
    exact_mod_cast h
  have hp : 4 * f (OMA.S_mo_47849.toR p) =
      -(4 * ((p.1 : ℝ) - 2 * (p.2 : ℝ)) ^ 2 + (2 * (p.2 : ℝ) - 1) ^ 2) := by
    simp only [f, OMA.S_mo_47849.toR]
    ring
  have hq : 4 * f (OMA.S_mo_47849.toR q) =
      -(4 * ((q.1 : ℝ) - 2 * (q.2 : ℝ)) ^ 2 + (2 * (q.2 : ℝ) - 1) ^ 2) := by
    simp only [f, OMA.S_mo_47849.toR]
    ring
  linarith

private lemma isStep_of_int {s t : (ℤ × ℤ) × (ℤ × ℤ)}
    (h1 : t.1 = s.2)
    (h2 : t.2 - s.2 ∈ ([(1, 0), (0, 1), (-1, 0), (0, -1)] : List (ℤ × ℤ)))
    (h3 : t.2 ≠ s.1)
    (h4 : 0 ≤ t.2.1 ∧ t.2.1 ≤ (2 : ℤ) ∧ 0 ≤ t.2.2 ∧ t.2.2 ≤ (2 : ℤ))
    (h5 : ∀ d ∈ ([(1, 0), (0, 1), (-1, 0), (0, -1)] : List (ℤ × ℤ)),
      s.2 + d ≠ s.1 → s.2 + d ≠ t.2 →
      (0 ≤ (s.2 + d).1 ∧ (s.2 + d).1 ≤ (2 : ℤ) ∧ 0 ≤ (s.2 + d).2 ∧ (s.2 + d).2 ≤ (2 : ℤ)) →
      (4 * (t.2.1 - 2 * t.2.2) ^ 2 + (2 * t.2.2 - 1) ^ 2 : ℤ) <
        4 * ((s.2 + d).1 - 2 * (s.2 + d).2) ^ 2 + (2 * (s.2 + d).2 - 1) ^ 2) :
    OMA.S_mo_47849.IsStep 2 f s t :=
  ⟨h1, h2, h3, h4, fun d hd hne1 hne2 hbox => Or.inl (f_toR_lt (h5 d hd hne1 hne2 hbox))⟩

private lemma w_isStep (k : ℕ) : OMA.S_mo_47849.IsStep 2 f (w k) (w (k + 1)) := by
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h
  · have h1 : (k + 5) % 6 = 5 := by omega
    have h2 : (k + 1) % 6 = 1 := by omega
    have h3 : (k + 1 + 5) % 6 = 0 := by omega
    simp only [w, h, h1, h2, h3, pt]
    exact isStep_of_int rfl (by decide) (by decide) (by decide) (by decide)
  · have h1 : (k + 5) % 6 = 0 := by omega
    have h2 : (k + 1) % 6 = 2 := by omega
    have h3 : (k + 1 + 5) % 6 = 1 := by omega
    simp only [w, h, h1, h2, h3, pt]
    exact isStep_of_int rfl (by decide) (by decide) (by decide) (by decide)
  · have h1 : (k + 5) % 6 = 1 := by omega
    have h2 : (k + 1) % 6 = 3 := by omega
    have h3 : (k + 1 + 5) % 6 = 2 := by omega
    simp only [w, h, h1, h2, h3, pt]
    exact isStep_of_int rfl (by decide) (by decide) (by decide) (by decide)
  · have h1 : (k + 5) % 6 = 2 := by omega
    have h2 : (k + 1) % 6 = 4 := by omega
    have h3 : (k + 1 + 5) % 6 = 3 := by omega
    simp only [w, h, h1, h2, h3, pt]
    exact isStep_of_int rfl (by decide) (by decide) (by decide) (by decide)
  · have h1 : (k + 5) % 6 = 3 := by omega
    have h2 : (k + 1) % 6 = 5 := by omega
    have h3 : (k + 1 + 5) % 6 = 4 := by omega
    simp only [w, h, h1, h2, h3, pt]
    exact isStep_of_int rfl (by decide) (by decide) (by decide) (by decide)
  · have h1 : (k + 5) % 6 = 4 := by omega
    have h2 : (k + 1) % 6 = 0 := by omega
    have h3 : (k + 1 + 5) % 6 = 5 := by omega
    simp only [w, h, h1, h2, h3, pt]
    exact isStep_of_int rfl (by decide) (by decide) (by decide) (by decide)

private lemma refutation :
    ¬ (∀ (n : ℕ) (f : ℝ × ℝ → ℝ) (m : ℝ × ℝ),
        (0 < m.1 ∧ m.1 < n ∧ 0 < m.2 ∧ m.2 < n) →
        (∀ q, q ≠ m → f q < f m) →
        Differentiable ℝ f →
        (∀ q, q ≠ m → fderiv ℝ f q ≠ 0) →
        (∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q}) →
        ∀ w : ℕ → (ℤ × ℤ) × (ℤ × ℤ),
          (w 0).2 - (w 0).1 ∈ OMA.S_mo_47849.dirs →
          (∀ k, OMA.S_mo_47849.IsStep n f (w k) (w (k + 1))) →
          ∀ k₀ p : ℕ, 0 < p → w (k₀ + p) = w k₀ →
            ∃ i j : ℤ,
              {x | ∃ k, k₀ ≤ k ∧ x = (w k).2} =
                {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} ∧
              (((j : ℝ) ≤ m.2 ∧ m.2 ≤ j + 1) ∨ ((i : ℝ) ≤ m.1 ∧ m.1 ≤ i + 1))) := by
  intro H
  have hm_box : 0 < m.1 ∧ m.1 < (2 : ℕ) ∧ 0 < m.2 ∧ m.2 < (2 : ℕ) := by
    simp only [m]
    norm_num
  have hw0 : (w 0).2 - (w 0).1 ∈ OMA.S_mo_47849.dirs := by
    dsimp only [w, pt, OMA.S_mo_47849.dirs]
    decide
  obtain ⟨i, j, hset, _⟩ := H 2 f m hm_box f_max differentiable_f fderiv_f_ne_zero
    strictConvex_superlevel w hw0 w_isStep 0 6 (by decide) rfl
  have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} :
      Set (ℤ × ℤ)) := by
    rw [← hset]
    exact ⟨3, Nat.zero_le 3, rfl⟩
  have hmem2 : ((2 : ℤ), (0 : ℤ)) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} :
      Set (ℤ × ℤ)) := by
    rw [← hset]
    exact ⟨1, Nat.zero_le 1, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem0 hmem2
  omega

end OMA.RefutB44_mo_47849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) :=
  OMA.RefutB44_mo_47849.refutation

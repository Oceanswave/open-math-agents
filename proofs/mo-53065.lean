import OMAStatements.S_mo_53065
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-53065`: Finite generation of `M_k` for transcendental `r`

Let `s = √2 ∈ ℂ` and suppose `r ∈ ℂ` is transcendental over `ℚ`. Given `h ∈ M_k r k`:

1. Form `P_poly h ∈ (ℚ[T])[u, v]` by substituting `x₁ = u + v`, `x₂ = T (u - v)`, and set
   `P = changeVar s h = map (aeval s) (P_poly h) ∈ ℂ[u, v]`.
2. Substituting `u = X - t`, `v = t` where `t = -(s / 4) r` recovers `h(X, s X + r)` as
   `g.comp (X - C t)` where `g = P(X, t)`, so `g.natDegree ≤ k`.
3. Since `-2 s` is algebraic over `ℚ` and `(-2 s) * t = r`, `t` is transcendental over `ℚ`.
   Reducing each coefficient of `P_poly h` modulo `T² - 2` expresses `g.coeff m` as
   `aeval t A + s * aeval t B` with `A, B ∈ ℚ[Y]`; squaring and comparing leading coefficients
   with `irrational_sqrt_two` forces `A = B = 0` for all `m > k`, hence `P.coeff d = 0` whenever
   `d 0 > k`.
4. Swapping `u` and `v` sends `changeVar s h` to `changeVar (-s) h`, and reducing modulo `T² - 2`
   shows `aeval s a = 0 ↔ aeval (-s) a = 0` for all `a ∈ ℚ[T]`, so `P.coeff d = 0` whenever
   `d 1 > k` as well.
5. Inverting the linear change of variables `x₁ = u + v, x₂ = s(u - v)` yields
   `d 0 + d 1 ≤ 2 k` for every `d ∈ h.support`. Thus `(M_k r k).toIntSubmodule` lies inside the
   finitely generated `ℤ`-submodule spanned by monomials of total degree `≤ 2 k`, which is
   Noetherian over `ℤ`, hence `(M_k r k).FG`.
-/

namespace OMA.S_mo_53065.ProofAux

open OMA.S_mo_53065

private noncomputable def s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

private lemma s_sq : s ^ 2 = 2 := by
  dsimp only [s]
  norm_cast
  exact Real.sq_sqrt (by norm_num)

private lemma s_ne_zero : s ≠ 0 := by
  intro h0
  have h2 := s_sq
  rw [h0, zero_pow (by decide)] at h2
  norm_num at h2

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hreal : ((|q| : ℚ) : ℝ) ^ 2 = 2 := by
    have habs : (|q| : ℚ) ^ 2 = 2 := by rw [sq_abs, hq]
    exact_mod_cast habs
  have hsqrt : Real.sqrt 2 = ((|q| : ℚ) : ℝ) := by
    rw [← hreal]
    exact Real.sqrt_sq (by exact_mod_cast abs_nonneg q)
  exact irrational_sqrt_two.ne_rat |q| hsqrt

private lemma rat_add_mul_s_eq_zero {c₀ c₁ : ℚ} (h : (c₀ : ℂ) + (c₁ : ℂ) * s = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hc1 : c₁ = 0 := by
    by_contra h1
    have h1c : (c₁ : ℂ) ≠ 0 := by exact_mod_cast h1
    have hs_eq : s = ((-c₀ / c₁ : ℚ) : ℂ) := by
      push_cast
      field_simp [h1c]
      linear_combination h
    have hsq_c : (((-c₀ / c₁ : ℚ) ^ 2 : ℚ) : ℂ) = (2 : ℂ) := by
      rw [Rat.cast_pow, ← hs_eq, s_sq]
    have hsq_q : (-c₀ / c₁ : ℚ) ^ 2 = 2 := by exact_mod_cast hsq_c
    exact rat_sq_ne_two (-c₀ / c₁) hsq_q
  subst hc1
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

private noncomputable def minPolyS : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2

private lemma minPolyS_monic : minPolyS.Monic :=
  Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide)

private lemma aeval_s_minPolyS : Polynomial.aeval s minPolyS = 0 := by
  simp [minPolyS, s_sq]

private lemma aeval_neg_s_minPolyS : Polynomial.aeval (-s) minPolyS = 0 := by
  simp [minPolyS, s_sq]

private lemma mod_minPolyS_eq (a : Polynomial ℚ) :
    a %ₘ minPolyS =
      Polynomial.monomial 0 ((a %ₘ minPolyS).coeff 0) +
      Polynomial.monomial 1 ((a %ₘ minPolyS).coeff 1) := by
  set rem := a %ₘ minPolyS
  have hdeg_lt : rem.degree < (2 : ℕ) := by
    have hm : minPolyS.degree = (2 : ℕ) := Polynomial.degree_X_pow_sub_C (by decide) (2 : ℚ)
    rw [← hm]
    exact Polynomial.degree_modByMonic_lt a minPolyS_monic
  have hnat_lt : rem.natDegree < 2 := by
    by_cases h0 : rem = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg_lt
  have hsum := Polynomial.as_sum_range' rem 2 hnat_lt
  simpa [Finset.sum_range_succ] using hsum

private lemma aeval_s_eq_mod (a : Polynomial ℚ) :
    Polynomial.aeval s a =
      (((a %ₘ minPolyS).coeff 0 : ℚ) : ℂ) + (((a %ₘ minPolyS).coeff 1 : ℚ) : ℂ) * s := by
  have hdiv := Polynomial.modByMonic_add_div a minPolyS
  conv_lhs => rw [← hdiv]
  rw [map_add, map_mul, aeval_s_minPolyS, zero_mul, add_zero, mod_minPolyS_eq a, map_add,
    Polynomial.aeval_monomial, Polynomial.aeval_monomial]
  simp

private lemma aeval_neg_s_eq_mod (a : Polynomial ℚ) :
    Polynomial.aeval (-s) a =
      (((a %ₘ minPolyS).coeff 0 : ℚ) : ℂ) + (-((a %ₘ minPolyS).coeff 1 : ℚ) : ℂ) * s := by
  have hdiv := Polynomial.modByMonic_add_div a minPolyS
  conv_lhs => rw [← hdiv]
  rw [map_add, map_mul, aeval_neg_s_minPolyS, zero_mul, add_zero, mod_minPolyS_eq a, map_add,
    Polynomial.aeval_monomial, Polynomial.aeval_monomial]
  simp [mul_neg, neg_mul]

private lemma aeval_s_eq_zero_iff (a : Polynomial ℚ) :
    Polynomial.aeval s a = 0 ↔ Polynomial.aeval (-s) a = 0 := by
  rw [aeval_s_eq_mod, aeval_neg_s_eq_mod]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := rat_add_mul_s_eq_zero h
    simp [h0, h1]
  · intro h
    have h' : (((a %ₘ minPolyS).coeff 0 : ℚ) : ℂ) +
        ((-(a %ₘ minPolyS).coeff 1 : ℚ) : ℂ) * s = 0 := by
      simpa using h
    obtain ⟨h0, h1⟩ := rat_add_mul_s_eq_zero h'
    have h1' : (a %ₘ minPolyS).coeff 1 = 0 := neg_eq_zero.mp h1
    simp [h0, h1']

private lemma transcendental_scaled {r : ℂ} (hr : Transcendental ℚ r) :
    Transcendental ℚ (-(s / 4) * r) := by
  intro ht
  have halg_s : IsAlgebraic ℚ (-2 * s) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 8, ?_, ?_⟩
    · intro h0
      have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
      norm_num at hev
    · simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
      have hcalc : (-2 * s) ^ 2 = 4 * s ^ 2 := by ring
      rw [hcalc, s_sq]
      norm_num
  have hprod : IsAlgebraic ℚ ((-2 * s) * (-(s / 4) * r)) := halg_s.mul ht
  have heq : (-2 * s) * (-(s / 4) * r) = r := by
    have : (-2 * s) * (-(s / 4) * r) = (s ^ 2 / 2) * r := by ring
    rw [this, s_sq]
    norm_num
  rw [heq] at hprod
  exact hr hprod

private lemma poly_pair_aeval_eq_zero {t : ℂ} (ht : Transcendental ℚ t)
    (A B : Polynomial ℚ) (h : Polynomial.aeval t A + s * Polynomial.aeval t B = 0) :
    A = 0 ∧ B = 0 := by
  have hsq_eval : Polynomial.aeval t (A ^ 2 - Polynomial.C 2 * B ^ 2) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    have hA : Polynomial.aeval t A = -(s * Polynomial.aeval t B) := eq_neg_of_add_eq_zero_left h
    rw [hA]
    have : (-(s * Polynomial.aeval t B)) ^ 2 = s ^ 2 * Polynomial.aeval t B ^ 2 := by ring
    rw [this, s_sq]
    ring
  have hpoly : A ^ 2 - Polynomial.C 2 * B ^ 2 = 0 := by
    by_contra hne
    exact ht ⟨A ^ 2 - Polynomial.C 2 * B ^ 2, hne, hsq_eval⟩
  have hAB : A ^ 2 = Polynomial.C 2 * B ^ 2 := sub_eq_zero.mp hpoly
  have hB : B = 0 := by
    by_contra hB0
    have hBlc : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
    have hB2lc : (B ^ 2).leadingCoeff = B.leadingCoeff ^ 2 :=
      Polynomial.leadingCoeff_pow' (pow_ne_zero 2 hBlc)
    have hA0 : A ≠ 0 := by
      intro hA
      rw [hA, zero_pow (by decide)] at hAB
      have hlc := congrArg Polynomial.leadingCoeff hAB
      have hmul_ne : (Polynomial.C (2 : ℚ)).leadingCoeff * (B ^ 2).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_C, hB2lc]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hBlc)
      rw [Polynomial.leadingCoeff_zero, Polynomial.leadingCoeff_mul' hmul_ne,
        Polynomial.leadingCoeff_C, hB2lc] at hlc
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hBlc) hlc.symm
    have hAlc : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
    have hA2lc : (A ^ 2).leadingCoeff = A.leadingCoeff ^ 2 :=
      Polynomial.leadingCoeff_pow' (pow_ne_zero 2 hAlc)
    have hmul_ne : (Polynomial.C (2 : ℚ)).leadingCoeff * (B ^ 2).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_C, hB2lc]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hBlc)
    have hlc := congrArg Polynomial.leadingCoeff hAB
    rw [hA2lc, Polynomial.leadingCoeff_mul' hmul_ne, Polynomial.leadingCoeff_C, hB2lc] at hlc
    have hq2 : (A.leadingCoeff / B.leadingCoeff) ^ 2 = 2 := by
      rw [div_pow, hlc]
      field_simp [hBlc]
    exact rat_sq_ne_two (A.leadingCoeff / B.leadingCoeff) hq2
  subst hB
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hAB
  exact ⟨eq_zero_of_pow_eq_zero hAB, rfl⟩

private noncomputable def polyLift (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial (Fin 2) (Polynomial ℚ) :=
  MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) (Polynomial ℚ)))
    ![MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.C Polynomial.X * (MvPolynomial.X 0 - MvPolynomial.X 1)] h

private noncomputable def changeVar (α : ℂ) (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℂ))
    ![MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.C α * (MvPolynomial.X 0 - MvPolynomial.X 1)] h

private lemma map_polyLift (α : ℂ) (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.map (Polynomial.aeval α).toRingHom (polyLift h) = changeVar α h := by
  unfold polyLift changeVar
  rw [MvPolynomial.eval₂_comp_left (MvPolynomial.map (Polynomial.aeval α).toRingHom)]
  congr 1
  · ext n
    simp [eq_intCast]
  · ext i
    fin_cases i <;> simp

private lemma rename_swap_changeVar (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (changeVar s h) = changeVar (-s) h := by
  change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom (changeVar s h) =
    changeVar (-s) h
  unfold changeVar
  rw [MvPolynomial.eval₂_comp_left
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom]
  congr 1
  · ext n
    simp [eq_intCast]
  · ext i
    fin_cases i
    · simp [add_comm]
    · simp only [Fin.mk_one, Fin.isValue, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, MvPolynomial.rename_C,
        MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, map_neg]
      ring

private lemma eval_orig_eq_comp (r : ℂ) (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ))
      ![Polynomial.X, Polynomial.C s * Polynomial.X + Polynomial.C r] h =
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (-(s / 4) * r)]
      (changeVar s h)).comp (Polynomial.X - Polynomial.C (-(s / 4) * r)) := by
  set t : ℂ := -(s / 4) * r
  let ev : Polynomial ℂ →+* Polynomial ℂ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C t)
  change _ = ev (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C t] (changeVar s h))
  rw [MvPolynomial.eval₂_comp_left ev]
  change _ = MvPolynomial.eval₂Hom (ev.comp Polynomial.C) (ev ∘ ![Polynomial.X, Polynomial.C t])
    (changeVar s h)
  unfold changeVar
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext n
    simp [eq_intCast]
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_X, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, RingHom.comp_apply,
        ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hst : -(s * (2 * t)) = r := by
        dsimp only [t]
        have : -(s * (2 * (-(s / 4) * r))) = (s ^ 2 / 2) * r := by ring
        rw [this, s_sq]
        norm_num
      have hC : Polynomial.C s * (Polynomial.X - Polynomial.C t - Polynomial.C t) =
          Polynomial.C s * Polynomial.X + Polynomial.C (-(s * (2 * t))) := by
        simp only [map_neg, map_mul, map_ofNat]
        ring
      rw [hC, hst]

private lemma coeff_eval_X_C (Q : MvPolynomial (Fin 2) ℂ) (t : ℂ) (m : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C t] Q).coeff m =
      ∑ d ∈ Q.support, if d 0 = m then Q.coeff d * t ^ (d 1) else 0 := by
  conv_lhs => rw [Q.as_sum]
  change (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C t]
    (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d))).coeff m = _
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C t]
    (MvPolynomial.monomial d (Q.coeff d))).coeff m = _
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hterm : Polynomial.C (Q.coeff d) * (Polynomial.X ^ d 0 * Polynomial.C t ^ d 1) =
      Polynomial.C (Q.coeff d * t ^ d 1) * Polynomial.X ^ d 0 := by
    rw [map_mul, map_pow]
    ring
  rw [hterm, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d 0 = m
  · simp [h]
  · simp [h, Ne.symm h]

private lemma support_bound {r : ℂ} (hr : Transcendental ℚ r) (k : ℕ)
    {h : MvPolynomial (Fin 2) ℤ} (hh : h ∈ M_k r k) :
    ∀ d ∈ h.support, d 0 < 2 * k + 1 ∧ d 1 < 2 * k + 1 := by
  classical
  set P : MvPolynomial (Fin 2) ℂ := changeVar s h
  set Qp : MvPolynomial (Fin 2) (Polynomial ℚ) := polyLift h
  set t : ℂ := -(s / 4) * r
  have ht : Transcendental ℚ t := transcendental_scaled hr
  have hP_eq : P = MvPolynomial.map (Polynomial.aeval s).toRingHom Qp :=
    (map_polyLift s h).symm
  set g : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C t] P
  have hg_deg : g.natDegree ≤ k := by
    have heq := eval_orig_eq_comp r h
    have hdeg_lin : (Polynomial.X - Polynomial.C t).natDegree = 1 := Polynomial.natDegree_X_sub_C t
    have hcomp : (g.comp (Polynomial.X - Polynomial.C t)).natDegree = g.natDegree := by
      rw [Polynomial.natDegree_comp, hdeg_lin, mul_one]
    have hhh : (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ))
        ![Polynomial.X, Polynomial.C s * Polynomial.X + Polynomial.C r] h).natDegree ≤ k := hh
    rw [heq] at hhh
    change (g.comp (Polynomial.X - Polynomial.C t)).natDegree ≤ k at hhh
    rwa [hcomp] at hhh
  have hdeg0 : ∀ d : Fin 2 →₀ ℕ, k < d 0 → P.coeff d = 0 := by
    intro d₀ hd0
    set m : ℕ := d₀ 0
    have hgm : g.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hd0)
    have hsupp_sub : P.support ⊆ Qp.support := by
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro h0
      apply hd
      rw [hP_eq, MvPolynomial.coeff_map, h0, map_zero]
    let c0 : (Fin 2 →₀ ℕ) → ℚ := fun d => (Qp.coeff d %ₘ minPolyS).coeff 0
    let c1 : (Fin 2 →₀ ℕ) → ℚ := fun d => (Qp.coeff d %ₘ minPolyS).coeff 1
    have hP_coeff : ∀ d, P.coeff d = (c0 d : ℂ) + s * (c1 d : ℂ) := by
      intro d
      rw [hP_eq, MvPolynomial.coeff_map]
      change Polynomial.aeval s (Qp.coeff d) = _
      rw [aeval_s_eq_mod]
      ring
    let A : Polynomial ℚ :=
      ∑ d ∈ Qp.support, if d 0 = m then Polynomial.monomial (d 1) (c0 d) else 0
    let B : Polynomial ℚ :=
      ∑ d ∈ Qp.support, if d 0 = m then Polynomial.monomial (d 1) (c1 d) else 0
    have hgm_eq : g.coeff m = Polynomial.aeval t A + s * Polynomial.aeval t B := by
      rw [coeff_eval_X_C]
      have hsum_ext :
          (∑ d ∈ P.support, if d 0 = m then P.coeff d * t ^ d 1 else 0) =
          ∑ d ∈ Qp.support, if d 0 = m then P.coeff d * t ^ d 1 else 0 := by
        refine Finset.sum_subset hsupp_sub fun d _ hdP => ?_
        have hc0 : P.coeff d = 0 := by
          by_contra hne
          exact hdP (MvPolynomial.mem_support_iff.mpr hne)
        simp [hc0]
      rw [hsum_ext]
      dsimp only [A, B]
      rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hdm
      · rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hP_coeff d]
        simp only [eq_ratCast]
        ring
      · simp
    rw [hgm_eq] at hgm
    obtain ⟨hA0, hB0⟩ := poly_pair_aeval_eq_zero ht A B hgm
    by_cases hd0_mem : d₀ ∈ Qp.support
    · have hc0_zero : c0 d₀ = 0 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff (d₀ 1)) hA0
        rw [Polynomial.coeff_zero] at h
        dsimp only [A] at h
        rw [Polynomial.finsetSum_coeff] at h
        have hsingle : (∑ d ∈ Qp.support,
            (if d 0 = m then Polynomial.monomial (d 1) (c0 d) else 0).coeff (d₀ 1)) = c0 d₀ := by
          rw [Finset.sum_eq_single d₀]
          · simp [m]
          · intro d _ hne
            split_ifs with hdm
            · rw [Polynomial.coeff_monomial, if_neg]
              intro hd1
              apply hne
              ext i
              fin_cases i
              · exact hdm
              · exact hd1
            · simp
          · intro hnot
            exact False.elim (hnot hd0_mem)
        rw [hsingle] at h
        exact h
      have hc1_zero : c1 d₀ = 0 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff (d₀ 1)) hB0
        rw [Polynomial.coeff_zero] at h
        dsimp only [B] at h
        rw [Polynomial.finsetSum_coeff] at h
        have hsingle : (∑ d ∈ Qp.support,
            (if d 0 = m then Polynomial.monomial (d 1) (c1 d) else 0).coeff (d₀ 1)) = c1 d₀ := by
          rw [Finset.sum_eq_single d₀]
          · simp [m]
          · intro d _ hne
            split_ifs with hdm
            · rw [Polynomial.coeff_monomial, if_neg]
              intro hd1
              apply hne
              ext i
              fin_cases i
              · exact hdm
              · exact hd1
            · simp
          · intro hnot
            exact False.elim (hnot hd0_mem)
        rw [hsingle] at h
        exact h
      rw [hP_coeff d₀, hc0_zero, hc1_zero]
      simp
    · rw [hP_eq, MvPolynomial.coeff_map]
      have hq0 : Qp.coeff d₀ = 0 := by
        by_contra hne
        exact hd0_mem (MvPolynomial.mem_support_iff.mpr hne)
      rw [hq0, map_zero]
  have hdeg1 : ∀ d : Fin 2 →₀ ℕ, k < d 1 → P.coeff d = 0 := by
    intro d hd1
    let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    set d' : Fin 2 →₀ ℕ := d.mapDomain sw
    have hd'0 : d' 0 = d 1 := by
      have h := Finsupp.mapDomain_apply sw.injective d (1 : Fin 2)
      simp [d', sw] at h ⊢
    have hPd' : P.coeff d' = 0 := hdeg0 d' (by omega)
    have hQs : Polynomial.aeval s (Qp.coeff d') = 0 := by
      have h := hPd'
      rw [hP_eq, MvPolynomial.coeff_map] at h
      exact h
    have hQns : Polynomial.aeval (-s) (Qp.coeff d') = 0 :=
      (aeval_s_eq_zero_iff (Qp.coeff d')).mp hQs
    have hPns : (changeVar (-s) h).coeff d' = 0 := by
      rw [← map_polyLift (-s) h, MvPolynomial.coeff_map]
      exact hQns
    rw [← rename_swap_changeVar h] at hPns
    exact (MvPolynomial.coeff_rename_mapDomain sw sw.injective P d).symm.trans hPns
  let u : MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.X 0 + MvPolynomial.C s⁻¹ * MvPolynomial.X 1) * MvPolynomial.C (2⁻¹ : ℂ)
  let v : MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.X 0 - MvPolynomial.C s⁻¹ * MvPolynomial.X 1) * MvPolynomial.C (2⁻¹ : ℂ)
  have hu_deg : u.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have hv_deg : v.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have hinv : MvPolynomial.map (Int.castRingHom ℂ) h =
      MvPolynomial.eval₂ MvPolynomial.C ![u, v] P := by
    change MvPolynomial.map (Int.castRingHom ℂ) h =
      MvPolynomial.eval₂Hom MvPolynomial.C ![u, v] (changeVar s h)
    unfold changeVar
    rw [MvPolynomial.eval₂_comp_left]
    have hmap_eval : MvPolynomial.map (Int.castRingHom ℂ) h =
        MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ)) MvPolynomial.X h := by
      change (MvPolynomial.map (Int.castRingHom ℂ)) h =
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ)) MvPolynomial.X) h
      congr 1
      ext <;> simp
    rw [hmap_eval]
    congr 1
    · ext n
      simp [eq_intCast]
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_add,
          MvPolynomial.eval₂_X, u, v]
        have hhalf : MvPolynomial.C (2⁻¹ : ℂ) + MvPolynomial.C (2⁻¹ : ℂ) =
            (1 : MvPolynomial (Fin 2) ℂ) := by
          rw [← map_add, show (2⁻¹ : ℂ) + (2⁻¹ : ℂ) = 1 by norm_num, map_one]
        conv_lhs =>
          rw [show MvPolynomial.X (0 : Fin 2) =
              MvPolynomial.X 0 * (MvPolynomial.C (2⁻¹ : ℂ) + MvPolynomial.C (2⁻¹ : ℂ)) by
            rw [hhalf, mul_one]]
        ring
      · simp only [Fin.mk_one, Fin.isValue, Function.comp_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, u, v]
        have hss : MvPolynomial.C s * MvPolynomial.C s⁻¹ = (1 : MvPolynomial (Fin 2) ℂ) := by
          rw [← map_mul, mul_inv_cancel₀ s_ne_zero, map_one]
        have hhalf : MvPolynomial.C (2⁻¹ : ℂ) + MvPolynomial.C (2⁻¹ : ℂ) =
            (1 : MvPolynomial (Fin 2) ℂ) := by
          rw [← map_add, show (2⁻¹ : ℂ) + (2⁻¹ : ℂ) = 1 by norm_num, map_one]
        conv_lhs =>
          rw [show MvPolynomial.X (1 : Fin 2) =
              (MvPolynomial.C s * MvPolynomial.C s⁻¹) *
              (MvPolynomial.C (2⁻¹ : ℂ) + MvPolynomial.C (2⁻¹ : ℂ)) * MvPolynomial.X 1 by
            rw [hss, hhalf, mul_one, one_mul]]
        ring
  have hdeg_map : (MvPolynomial.map (Int.castRingHom ℂ) h).totalDegree ≤ 2 * k := by
    rw [hinv]
    conv_lhs => rw [P.as_sum]
    change (MvPolynomial.eval₂Hom MvPolynomial.C ![u, v]
      (∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d))).totalDegree ≤ 2 * k
    rw [map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
    have hd0 : d 0 ≤ k := by
      by_contra hgt
      push Not at hgt
      exact (MvPolynomial.mem_support_iff.mp hd) (hdeg0 d hgt)
    have hd1 : d 1 ≤ k := by
      by_contra hgt
      push Not at hgt
      exact (MvPolynomial.mem_support_iff.mp hd) (hdeg1 d hgt)
    change (MvPolynomial.eval₂ MvPolynomial.C ![u, v]
      (MvPolynomial.monomial d (P.coeff d))).totalDegree ≤ 2 * k
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff d)) (u ^ d 0 * v ^ d 1)
    rw [MvPolynomial.totalDegree_C, zero_add] at h1
    have h2 := MvPolynomial.totalDegree_mul (u ^ d 0) (v ^ d 1)
    have h3 := MvPolynomial.totalDegree_pow u (d 0)
    have h4 := MvPolynomial.totalDegree_pow v (d 1)
    calc
      (MvPolynomial.C (P.coeff d) * (u ^ d 0 * v ^ d 1)).totalDegree
          ≤ (u ^ d 0 * v ^ d 1).totalDegree := h1
      _ ≤ (u ^ d 0).totalDegree + (v ^ d 1).totalDegree := h2
      _ ≤ d 0 * u.totalDegree + d 1 * v.totalDegree := Nat.add_le_add h3 h4
      _ ≤ d 0 * 1 + d 1 * 1 := Nat.add_le_add (Nat.mul_le_mul_left _ hu_deg)
          (Nat.mul_le_mul_left _ hv_deg)
      _ ≤ 2 * k := by omega
  intro d hd
  have hd_map : d ∈ (MvPolynomial.map (Int.castRingHom ℂ) h).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    have hne : h.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    change ((h.coeff d : ℤ) : ℂ) ≠ 0
    exact Int.cast_ne_zero.mpr hne
  have hsum_le : d.sum (fun _ e => e) ≤ 2 * k :=
    (MvPolynomial.le_totalDegree hd_map).trans hdeg_map
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum_le
  omega

lemma main_proof :
    ∀ (r : ℂ), Transcendental ℚ r → ∀ k : ℕ, (M_k r k).FG := by
  classical
  intro r hr k
  rw [← (M_k r k).toIntSubmodule_toAddSubgroup, ← Submodule.fg_iff_addSubgroup_fg]
  let T : Finset (MvPolynomial (Fin 2) ℤ) :=
    (Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1)).image
      (fun p => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) (1 : ℤ))
  have hnoeth : IsNoetherian ℤ (Submodule.span ℤ (T : Set (MvPolynomial (Fin 2) ℤ))) :=
    isNoetherian_span_of_finite ℤ T.finite_toSet
  refine isNoetherian_submodule.mp hnoeth (M_k r k).toIntSubmodule ?_
  intro h hh
  have hmem : h ∈ M_k r k := hh
  rw [h.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hd0, hd1⟩ := support_bound hr k hmem d hd
  have hmono_eq : MvPolynomial.monomial d (h.coeff d) =
      h.coeff d • MvPolynomial.monomial d (1 : ℤ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmono_eq]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(d 0, d 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd0, Finset.mem_range.mpr hd1⟩, ?_⟩
  refine congrArg (fun s => MvPolynomial.monomial s (1 : ℤ)) ?_
  ext i
  fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.isValue]

end OMA.S_mo_53065.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_53065.main :=
  OMA.S_mo_53065.ProofAux.main_proof

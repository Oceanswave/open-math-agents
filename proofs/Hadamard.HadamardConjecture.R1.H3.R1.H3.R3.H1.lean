import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Stanton–Sprott twin prime power Hadamard matrices

For twin prime powers `q` and `q + 2` with `q ≡ 1 (mod 4)`, we build a Hadamard matrix of order
`q * (q + 2) + 1 = (q + 1) ^ 2` by bordering the group-developed matrix of the Stanton–Sprott
`±1` sequence on `GF(q) × GF(q + 2)`.
-/

open Matrix

namespace OMAStantonSprott

section FieldSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def chi (x : F) : ℝ := ((quadraticChar F x : ℤ) : ℝ)

def ind0 {α : Type*} [Zero α] [DecidableEq α] (x : α) : ℝ := if x = 0 then 1 else 0

lemma chi_zero : chi (0 : F) = 0 := by simp [chi]

lemma chi_mul (x y : F) : chi (x * y) = chi x * chi y := by
  simp only [chi, map_mul, Int.cast_mul]

lemma chi_sq_one {x : F} (hx : x ≠ 0) : chi x * chi x = 1 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (quadraticChar_sq_one hx)
  simpa [chi, sq] using h

lemma chi_dichotomy {x : F} (hx : x ≠ 0) : chi x = 1 ∨ chi x = -1 := by
  rcases quadraticChar_dichotomy hx with h | h <;> simp [chi, h]

lemma sum_ind0 {α : Type*} [Fintype α] [Zero α] [DecidableEq α] :
    ∑ x : α, ind0 x = 1 := by
  simp [ind0]

lemma sum_ind0_shift {α : Type*} [AddGroup α] [Fintype α] [DecidableEq α] (d : α) :
    ∑ x : α, ind0 (x - d) = 1 :=
  (Fintype.sum_equiv (Equiv.subRight d) _ ind0 (fun _ => rfl)).trans sum_ind0

lemma sum_ind0_mul_shift {α : Type*} [AddGroup α] [Fintype α] [DecidableEq α] (d : α) :
    ∑ x : α, ind0 x * ind0 (x - d) = ind0 d := by
  rw [Finset.sum_eq_single 0]
  · simp [ind0, neg_eq_zero]
  · intro x _ hx0; simp [ind0, hx0]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma sum_chi (hF : ringChar F ≠ 2) : ∑ x : F, chi x = 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (quadraticChar_sum_zero hF)
  simpa [chi] using h

lemma sum_chi_shift (hF : ringChar F ≠ 2) (d : F) : ∑ x : F, chi (x - d) = 0 :=
  (Fintype.sum_equiv (Equiv.subRight d) _ chi (fun _ => rfl)).trans (sum_chi hF)

lemma sum_chi_mul_ind0_shift (d : F) : ∑ x : F, chi x * ind0 (x - d) = chi d := by
  rw [Finset.sum_eq_single d]
  · simp [ind0]
  · intro x _ hxd; simp [ind0, sub_ne_zero.mpr hxd]
  · intro h; exact absurd (Finset.mem_univ d) h

lemma sum_ind0_mul_chi_shift (d : F) : ∑ x : F, ind0 x * chi (x - d) = chi (-d) := by
  rw [Finset.sum_eq_single 0]
  · simp [ind0]
  · intro x _ hx0; simp [ind0, hx0]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma sum_chi_mul_one_add_ind0 (hF : ringChar F ≠ 2) (d : F) :
    ∑ x : F, chi x * (1 + ind0 (x - d)) = chi d := by
  simp only [mul_add, mul_one, Finset.sum_add_distrib, sum_chi hF, zero_add,
    sum_chi_mul_ind0_shift]

lemma sum_one_add_ind0_mul_chi (hF : ringChar F ≠ 2) (d : F) :
    ∑ x : F, (1 + ind0 x) * chi (x - d) = chi (-d) := by
  simp only [add_mul, one_mul, Finset.sum_add_distrib, sum_chi_shift hF, zero_add,
    sum_ind0_mul_chi_shift]

lemma sum_one_add_ind0_mul_shift {α : Type*} [AddGroup α] [Fintype α] [DecidableEq α] (d : α) :
    ∑ x : α, (1 + ind0 x) * (1 + ind0 (x - d)) = (Fintype.card α : ℝ) + 2 + ind0 d := by
  have h : ∀ x : α, (1 + ind0 x) * (1 + ind0 (x - d)) =
      (1 : ℝ) + ind0 (x - d) + ind0 x + ind0 x * ind0 (x - d) := fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_ind0_shift, sum_ind0, sum_ind0_mul_shift]
  ring

lemma sum_one_add_ind0_mul_neg_ind0 {α : Type*} [AddGroup α] [Fintype α] [DecidableEq α] (d : α) :
    ∑ x : α, (1 + ind0 x) * (-ind0 (x - d)) = -(1 + ind0 d) := by
  have h : ∀ x : α, (1 + ind0 x) * (-ind0 (x - d)) =
      -(ind0 (x - d)) + -(ind0 x * ind0 (x - d)) := fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_ind0_shift, sum_ind0_mul_shift]
  ring

lemma sum_neg_ind0_mul_one_add_ind0 {α : Type*} [AddGroup α] [Fintype α] [DecidableEq α] (d : α) :
    ∑ x : α, (-ind0 x) * (1 + ind0 (x - d)) = -(1 + ind0 d) := by
  have h : ∀ x : α, (-ind0 x) * (1 + ind0 (x - d)) =
      -(ind0 x) + -(ind0 x * ind0 (x - d)) := fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_ind0, sum_ind0_mul_shift]
  ring

lemma sum_qchar_mul_shift (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x - d) = -1 := by
  have hjac : ∑ y : F, quadraticChar F y * quadraticChar F (1 - y) = -quadraticChar F (-1) := by
    have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic F).inv] at h
    exact h
  have hsqd : quadraticChar F d ^ 2 = 1 := quadraticChar_sq_one hd
  have hsqm : quadraticChar F (-1) ^ 2 = 1 :=
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  have hsum : ∑ x : F, quadraticChar F x * quadraticChar F (x - d) =
      ∑ y : F, quadraticChar F (-1) * (quadraticChar F y * quadraticChar F (1 - y)) := by
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ _ (fun y => ?_)
    have heq : (Equiv.mulLeft₀ d hd) y = d * y := rfl
    rw [heq, show d * y - d = (-1 : F) * (d * (1 - y)) by ring, map_mul, map_mul, map_mul]
    linear_combination -(quadraticChar F (-1) * quadraticChar F y * quadraticChar F (1 - y)) * hsqd
  rw [hsum, ← Finset.mul_sum, hjac]
  linear_combination -hsqm

lemma sum_chi_mul_shift_all (hF : ringChar F ≠ 2) (d : F) :
    ∑ x : F, chi x * chi (x - d) = if d = 0 then (Fintype.card F : ℝ) - 1 else -1 := by
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl]
    have h : ∀ x : F, chi x * chi (x - 0) = 1 - ind0 x := fun x => by
      by_cases hx : x = 0
      · subst hx; simp [ind0, chi_zero]
      · simp [ind0, hx, chi_sq_one hx]
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sum_ind0]
  · rw [if_neg hd]
    have h := congrArg (Int.cast : ℤ → ℝ) (sum_qchar_mul_shift hF hd)
    push_cast at h
    simpa [chi] using h

end FieldSums

section TwinMatrix

variable {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
  [Field F₂] [Fintype F₂] [DecidableEq F₂]

noncomputable def ss (p : F₁ × F₂) : ℝ :=
  chi p.1 * chi p.2 + (1 + ind0 p.1) * ind0 p.2 - ind0 p.1

lemma ss_mem (p : F₁ × F₂) : ss p ∈ ({1, -1} : Finset ℝ) := by
  by_cases h2 : p.2 = 0
  · simp [ss, ind0, h2, chi_zero]
  · by_cases h1 : p.1 = 0
    · simp [ss, ind0, h1, h2, chi_zero]
    · have hs : ss p = chi p.1 * chi p.2 := by simp [ss, ind0, h1, h2]
      rw [hs]
      rcases chi_dichotomy h1 with ha | ha <;> rcases chi_dichotomy h2 with hb | hb <;>
        simp [ha, hb]

lemma sum_ss (hF₁ : ringChar F₁ ≠ 2) (hF₂ : ringChar F₂ ≠ 2)
    (hcard : Fintype.card F₂ = Fintype.card F₁ + 2) :
    ∑ p : F₁ × F₂, ss p = -1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : F₁, ∀ y : F₂,
      ss (x, y) = chi x * chi y + (1 + ind0 x) * ind0 y + (-ind0 x) * (1 : ℝ) := by
    intro x y; unfold ss; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [sum_chi hF₁, sum_chi hF₂, sum_ind0,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  push_cast
  ring

lemma autocorr_ss (hF₁ : ringChar F₁ ≠ 2) (hF₂ : ringChar F₂ ≠ 2)
    (hneg₁ : quadraticChar F₁ (-1) = 1) (hneg₂ : quadraticChar F₂ (-1) = -1)
    (hcard : Fintype.card F₂ = Fintype.card F₁ + 2) (d : F₁ × F₂) :
    ∑ p : F₁ × F₂, ss p * ss (p - d) =
      if d = 0 then (Fintype.card F₁ : ℝ) * ((Fintype.card F₁ : ℝ) + 2) else -1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : F₁, ∀ y : F₂, ss (x, y) * ss ((x, y) - d) =
      (chi x * chi (x - d.1)) * (chi y * chi (y - d.2)) +
      (chi x * (1 + ind0 (x - d.1))) * (chi y * ind0 (y - d.2)) +
      (chi x * (-ind0 (x - d.1))) * (chi y * (1 : ℝ)) +
      ((1 + ind0 x) * chi (x - d.1)) * (ind0 y * chi (y - d.2)) +
      ((1 + ind0 x) * (1 + ind0 (x - d.1))) * (ind0 y * ind0 (y - d.2)) +
      ((1 + ind0 x) * (-ind0 (x - d.1))) * (ind0 y * (1 : ℝ)) +
      ((-ind0 x) * chi (x - d.1)) * ((1 : ℝ) * chi (y - d.2)) +
      ((-ind0 x) * (1 + ind0 (x - d.1))) * ((1 : ℝ) * ind0 (y - d.2)) +
      ((-ind0 x) * (-ind0 (x - d.1))) * ((1 : ℝ) * (1 : ℝ)) := by
    intro x y
    simp only [ss, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [sum_chi_mul_shift_all hF₁, sum_chi_mul_shift_all hF₂,
    sum_chi_mul_one_add_ind0 hF₁, sum_chi_mul_ind0_shift,
    sum_one_add_ind0_mul_chi hF₁, sum_ind0_mul_chi_shift,
    sum_one_add_ind0_mul_shift, sum_ind0_mul_shift,
    sum_one_add_ind0_mul_neg_ind0, sum_neg_ind0_mul_one_add_ind0,
    mul_one, one_mul, neg_mul_neg, sum_chi hF₂, sum_chi_shift hF₂,
    sum_ind0, sum_ind0_shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hcancel : chi (-d.1) * chi (-d.2) = -(chi d.1 * chi d.2) := by
    have h1 : chi (-d.1) = chi (-1 : F₁) * chi d.1 := by rw [← chi_mul, neg_one_mul]
    have h2 : chi (-d.2) = chi (-1 : F₂) * chi d.2 := by rw [← chi_mul, neg_one_mul]
    have hc1 : chi (-1 : F₁) = 1 := by simp [chi, hneg₁]
    have hc2 : chi (-1 : F₂) = -1 := by simp [chi, hneg₂]
    rw [h1, h2, hc1, hc2]
    ring
  rw [hcancel]
  push_cast
  have hd_eq : d = 0 ↔ d.1 = 0 ∧ d.2 = 0 := Prod.ext_iff
  by_cases h1 : d.1 = 0 <;> by_cases h2 : d.2 = 0
  · have hd0 : d = 0 := hd_eq.mpr ⟨h1, h2⟩
    simp only [ind0, if_pos hd0, if_pos h1, if_pos h2]
    ring
  · have hd0 : d ≠ 0 := fun hc => h2 (hd_eq.mp hc).2
    simp only [ind0, if_neg hd0, if_pos h1, if_neg h2]
    ring
  · have hd0 : d ≠ 0 := fun hc => h1 (hd_eq.mp hc).1
    simp only [ind0, if_neg hd0, if_neg h1, if_pos h2]
    ring
  · have hd0 : d ≠ 0 := fun hc => h1 (hd_eq.mp hc).1
    simp only [ind0, if_neg hd0, if_neg h1, if_neg h2]
    ring

noncomputable def H : Matrix (Option (F₁ × F₂)) (Option (F₁ × F₂)) ℝ := fun x y =>
  match x, y with
  | none, _ => 1
  | some _, none => 1
  | some a, some b => ss (a - b)

lemma H_mem (x y : Option (F₁ × F₂)) : H x y ∈ ({1, -1} : Finset ℝ) := by
  rcases x with _ | a <;> rcases y with _ | b
  · simp [H]
  · simp [H]
  · simp [H]
  · exact ss_mem (a - b)

lemma H_col (hF₁ : ringChar F₁ ≠ 2) (hF₂ : ringChar F₂ ≠ 2)
    (hneg₁ : quadraticChar F₁ (-1) = 1) (hneg₂ : quadraticChar F₂ (-1) = -1)
    (hcard : Fintype.card F₂ = Fintype.card F₁ + 2) (x y : Option (F₁ × F₂)) :
    ∑ z, H z x * H z y = if x = y then (((Fintype.card F₁ + 1) ^ 2 : ℕ) : ℝ) else 0 := by
  rw [Fintype.sum_option]
  rcases x with _ | a <;> rcases y with _ | b
  · rw [if_pos rfl]
    simp only [H, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      hcard]
    push_cast
    ring
  · simp only [H, one_mul, reduceCtorEq, if_false]
    have hsh : ∑ i : F₁ × F₂, ss (i - b) = ∑ i : F₁ × F₂, ss i :=
      Fintype.sum_equiv (Equiv.subRight b) _ ss (fun _ => rfl)
    rw [hsh, sum_ss hF₁ hF₂ hcard]
    ring
  · simp only [H, mul_one, reduceCtorEq, if_false]
    have hsh : ∑ i : F₁ × F₂, ss (i - a) = ∑ i : F₁ × F₂, ss i :=
      Fintype.sum_equiv (Equiv.subRight a) _ ss (fun _ => rfl)
    rw [hsh, sum_ss hF₁ hF₂ hcard]
    ring
  · simp only [H, one_mul, Option.some.injEq]
    have hshift : ∑ c : F₁ × F₂, ss (c - a) * ss (c - b) =
        ∑ u : F₁ × F₂, ss u * ss (u - (b - a)) := by
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun c => ?_)
      have heq : (Equiv.subRight a) c = c - a := rfl
      rw [heq, show c - a - (b - a) = c - b by abel]
    rw [hshift, autocorr_ss hF₁ hF₂ hneg₁ hneg₂ hcard (b - a)]
    by_cases hab : a = b
    · subst hab
      rw [sub_self, if_pos rfl, if_pos rfl]
      push_cast
      ring
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      rw [if_neg hba, if_neg hab]
      ring

theorem stanton_sprott (q : ℕ) (hF₁ : ringChar F₁ ≠ 2) (hF₂ : ringChar F₂ ≠ 2)
    (hneg₁ : quadraticChar F₁ (-1) = 1) (hneg₂ : quadraticChar F₂ (-1) = -1)
    (hc₁ : Fintype.card F₁ = q) (hc₂ : Fintype.card F₂ = q + 2) :
    ∃ M, Hadamard.IsHadamard' (n := (q + 1) ^ 2) M := by
  have hcard : Fintype.card F₂ = Fintype.card F₁ + 2 := by rw [hc₁, hc₂]
  have hopt : Fintype.card (Option (F₁ × F₂)) = (q + 1) ^ 2 := by
    simp only [Fintype.card_option, Fintype.card_prod, hc₁, hc₂]
    ring
  let e : Fin ((q + 1) ^ 2) ≃ Option (F₁ × F₂) := (Fintype.equivFinOfCardEq hopt).symm
  refine ⟨(H (F₁ := F₁) (F₂ := F₂)).submatrix e e, fun i j => H_mem _ _, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply, submatrix_apply]
  rw [show ∑ k, H (e k) (e i) * H (e k) (e j) = ∑ z, H z (e i) * H z (e j) from
    Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [H_col hF₁ hF₂ hneg₁ hneg₂ hcard, Matrix.natCast_apply, hc₁]
  simp [e.injective.eq_iff]

end TwinMatrix

end OMAStantonSprott

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3.H1 := by
  intro q hq hq2 hq4
  obtain ⟨p₁, k₁, hp₁, hk₁, hq_eq⟩ := hq
  obtain ⟨p₂, k₂, hp₂, hk₂, hq2_eq⟩ := hq2
  have hp₁' : p₁.Prime := Nat.prime_iff.mpr hp₁
  have hp₂' : p₂.Prime := Nat.prime_iff.mpr hp₂
  have : Fact p₁.Prime := ⟨hp₁'⟩
  have : Fact p₂.Prime := ⟨hp₂'⟩
  classical
  let _ : Fintype (GaloisField p₁ k₁) := Fintype.ofFinite _
  let _ : Fintype (GaloisField p₂ k₂) := Fintype.ofFinite _
  have hc₁ : Fintype.card (GaloisField p₁ k₁) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₁ k₁ hk₁.ne', hq_eq]
  have hc₂ : Fintype.card (GaloisField p₂ k₂) = q + 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₂ k₂ hk₂.ne', hq2_eq]
  have hp₁2 : p₁ ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := dvd_pow_self 2 hk₁.ne'
    omega
  have hp₂2 : p₂ ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := dvd_pow_self 2 hk₂.ne'
    omega
  have hF₁ : ringChar (GaloisField p₁ k₁) ≠ 2 := by
    rw [ringChar.eq (GaloisField p₁ k₁) p₁]; exact hp₁2
  have hF₂ : ringChar (GaloisField p₂ k₂) ≠ 2 := by
    rw [ringChar.eq (GaloisField p₂ k₂) p₂]; exact hp₂2
  have hneg₁ : quadraticChar (GaloisField p₁ k₁) (-1) = 1 := by
    rw [quadraticChar_neg_one hF₁, hc₁]
    exact ZMod.χ₄_nat_one_mod_four hq4
  have hneg₂ : quadraticChar (GaloisField p₂ k₂) (-1) = -1 := by
    rw [quadraticChar_neg_one hF₂, hc₂]
    exact ZMod.χ₄_nat_three_mod_four (by omega)
  exact OMAStantonSprott.stanton_sprott (F₁ := GaloisField p₁ k₁) (F₂ := GaloisField p₂ k₂)
    q hF₁ hF₂ hneg₁ hneg₂ hc₁ hc₂

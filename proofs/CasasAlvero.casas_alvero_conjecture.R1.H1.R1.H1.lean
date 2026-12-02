import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Casas–Alvero centered configurations with two distinct nonzero root locations

For a centered multiset `s` of `n ≥ 3` roots over a characteristic-zero field supported on
`{0, v, w}` (with `0, v, w` distinct and all present), we take order `i = n - 2`. The identity
`2 * (∏ (X + (z - r))).coeff (n - 2) = n * (n - 1) * z ^ 2 - ∑ r ^ 2` together with
`p * v + q * w = 0` and `n ≥ p + q + 1` forces non-vanishing at `z = 0`, `z = v`, and `z = w`.
-/

namespace OMACasasAlveroTwo

open Polynomial

noncomputable def prodLin {K : Type*} [CommRing K] (t : Multiset K) : K[X] :=
  (t.map (fun c => X + C c)).prod

lemma prodLin_cons {K : Type*} [CommRing K] (a : K) (t : Multiset K) :
    prodLin (a ::ₘ t) = (X + C a) * prodLin t := by
  simp only [prodLin, Multiset.map_cons, Multiset.prod_cons]

lemma prodLin_coeff_gt {K : Type*} [CommRing K] (t : Multiset K) :
    ∀ k : ℕ, t.card < k → (prodLin t).coeff k = 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    intro k hk
    simp only [prodLin, Multiset.map_zero, Multiset.prod_zero, coeff_one]
    exact if_neg hk.ne'
  | cons a t ih =>
    intro k hk
    rw [Multiset.card_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [prodLin_cons, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
      rw [ih k (by omega), ih (k + 1) (by omega), mul_zero, add_zero]

lemma prodLin_coeff_card {K : Type*} [CommRing K] (t : Multiset K) :
    (prodLin t).coeff t.card = 1 := by
  induction t using Multiset.induction_on with
  | empty => simp [prodLin]
  | cons a t ih =>
    simp only [prodLin_cons, Multiset.card_cons, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [ih, prodLin_coeff_gt t (t.card + 1) (by omega), mul_zero, add_zero]

lemma prodLin_coeff_card_sub_one {K : Type*} [CommRing K] (t : Multiset K) (ht : 1 ≤ t.card) :
    (prodLin t).coeff (t.card - 1) = t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp at ht
  | cons a t ih =>
    simp only [prodLin_cons, Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons]
    rcases Nat.eq_zero_or_pos t.card with h0 | hpos
    · have ht0 : t = 0 := Multiset.card_eq_zero.mp h0
      subst ht0
      simp [prodLin]
    · rw [add_mul, coeff_add, coeff_C_mul, prodLin_coeff_card]
      have hsucc : t.card = (t.card - 1) + 1 := by omega
      rw [hsucc, coeff_X_mul, ih hpos, mul_one, add_comm]

lemma two_mul_prodLin_coeff_card_sub_two {K : Type*} [CommRing K] (t : Multiset K)
    (ht : 2 ≤ t.card) :
    2 * (prodLin t).coeff (t.card - 2) = t.sum ^ 2 - (t.map (fun x => x ^ 2)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp at ht
  | cons a t ih =>
    rw [Multiset.card_cons] at ht ⊢
    rcases Nat.lt_or_ge t.card 2 with h1 | h2
    · have hc1 : t.card = 1 := by omega
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hc1
      rw [Multiset.card_singleton, show 1 + 1 - 2 = 0 by decide]
      simp only [prodLin, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton, add_mul, mul_add,
        coeff_add, coeff_X_mul_zero, coeff_C_mul, coeff_X_zero, coeff_C_zero]
      ring
    · have hsub : t.card + 1 - 2 = (t.card - 2) + 1 := by omega
      have hsub1 : (t.card - 2) + 1 = t.card - 1 := by omega
      rw [hsub]
      simp only [prodLin_cons, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, Multiset.sum_cons,
        Multiset.map_cons]
      rw [hsub1, prodLin_coeff_card_sub_one t (by omega)]
      have hih := ih h2
      linear_combination hih

lemma sum_map_sub {K : Type*} [CommRing K] (s : Multiset K) (z : K) :
    (s.map (fun r => z - r)).sum = (s.card : K) * z - s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

lemma sum_map_sub_sq {K : Type*} [CommRing K] (s : Multiset K) (z : K) :
    ((s.map (fun r => z - r)).map (fun x => x ^ 2)).sum =
      (s.card : K) * z ^ 2 - 2 * z * s.sum + (s.map (fun r => r ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

lemma coeff_shift_formula {K : Type*} [CommRing K] (s : Multiset K) (hsum : s.sum = 0)
    (hcard : 2 ≤ s.card) (z : K) :
    2 * ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff (s.card - 2) =
      (s.card : K) * ((s.card : K) - 1) * z ^ 2 - (s.map (fun r => r ^ 2)).sum := by
  have hmap : s.map (fun r => X + C (z - r)) =
      (s.map (fun r => z - r)).map (fun c => X + C c) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  have hc : (s.map (fun r => z - r)).card = s.card := Multiset.card_map _ _
  have h2 := two_mul_prodLin_coeff_card_sub_two (s.map (fun r => z - r)) (hc ▸ hcard)
  rw [hc] at h2
  change 2 * (prodLin (s.map (fun r => z - r))).coeff (s.card - 2) = _
  rw [h2, sum_map_sub, sum_map_sub_sq, hsum]
  ring

lemma support_decomp {K : Type*} [CommRing K] [DecidableEq K] {v w : K}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w) (s : Multiset K)
    (hsupp : ∀ r ∈ s, r = 0 ∨ r = v ∨ r = w) :
    s.card = s.count 0 + s.count v + s.count w ∧
    s.sum = (s.count v : K) * v + (s.count w : K) * w ∧
    (s.map (fun r => r ^ 2)).sum = (s.count v : K) * v ^ 2 + (s.count w : K) * w ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    obtain ⟨hcard, hsum, hsq⟩ := ih (fun x hx => hsupp x (Multiset.mem_cons_of_mem hx))
    rcases hsupp r (Multiset.mem_cons_self r s) with rfl | rfl | rfl
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons,
        Multiset.count_cons_self, Multiset.count_cons_of_ne hv0, Multiset.count_cons_of_ne hw0,
        hcard, hsum, hsq]
      exact ⟨by omega, by ring, by ring⟩
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons,
        Multiset.count_cons_self, Multiset.count_cons_of_ne hv0.symm,
        Multiset.count_cons_of_ne hvw.symm, Nat.cast_add, Nat.cast_one, hcard, hsum, hsq]
      exact ⟨by omega, by ring, by ring⟩
    · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons,
        Multiset.count_cons_self, Multiset.count_cons_of_ne hw0.symm,
        Multiset.count_cons_of_ne hvw, Nat.cast_add, Nat.cast_one, hcard, hsum, hsq]
      exact ⟨by omega, by ring, by ring⟩

lemma nz_at_root {K : Type*} [Field K] [CharZero K] {n p q : ℕ} {u p₂ : K}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : p + q + 1 ≤ n) (hu : u ≠ 0)
    (hqp : (q : K) * p₂ = ((p * (p + q) : ℕ) : K) * u ^ 2) :
    (n : K) * ((n : K) - 1) * u ^ 2 - p₂ ≠ 0 := by
  intro h0
  have heq : p₂ = (n : K) * ((n : K) - 1) * u ^ 2 := (sub_eq_zero.mp h0).symm
  have hcast : ((n : K) - 1) = ((n - 1 : ℕ) : K) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmul : ((p * (p + q) : ℕ) : K) * u ^ 2 = ((q * (n * (n - 1)) : ℕ) : K) * u ^ 2 := by
    rw [← hqp, heq, hcast]
    push_cast
    ring
  have hnat : p * (p + q) = q * (n * (n - 1)) :=
    Nat.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 hu) hmul)
  have hlt : p * (p + q) < q * (n * (n - 1)) := by
    calc p * (p + q) < n * (p + q) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      _ = 1 * (n * (n - 1)) := (one_mul _).symm
      _ ≤ q * (n * (n - 1)) := Nat.mul_le_mul_right _ hq
  omega

end OMACasasAlveroTwo

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H1 := by
  classical
  intro K _ _ s hsum hzero hdist htwo
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hdist
  obtain ⟨v, w, hv0, hw0, hvw, hsupp⟩ := htwo
  have hv_mem : v ∈ s := by
    rcases hsupp a ha with rfl | rfl | rfl
    · exact (ha0 rfl).elim
    · exact ha
    · rcases hsupp b hb with rfl | rfl | rfl
      · exact (hb0 rfl).elim
      · exact hb
      · exact (hab rfl).elim
  have hw_mem : w ∈ s := by
    rcases hsupp a ha with rfl | rfl | rfl
    · exact (ha0 rfl).elim
    · rcases hsupp b hb with rfl | rfl | rfl
      · exact (hb0 rfl).elim
      · exact (hab rfl).elim
      · exact hb
    · exact ha
  obtain ⟨hcard, hsum_vw, hp₂⟩ := OMACasasAlveroTwo.support_decomp hv0 hw0 hvw s hsupp
  set k := s.count 0
  set p := s.count v
  set q := s.count w
  change s.card = k + p + q at hcard
  change s.sum = (p : K) * v + (q : K) * w at hsum_vw
  change (s.map (fun r => r ^ 2)).sum = (p : K) * v ^ 2 + (q : K) * w ^ 2 at hp₂
  have hk1 : 1 ≤ k := Multiset.count_pos.mpr hzero
  have hp1 : 1 ≤ p := Multiset.count_pos.mpr hv_mem
  have hq1 : 1 ≤ q := Multiset.count_pos.mpr hw_mem
  have hsum0 : (p : K) * v + (q : K) * w = 0 := hsum_vw.symm.trans hsum
  have hqp₂ : (q : K) * (s.map (fun r => r ^ 2)).sum = ((p * (p + q) : ℕ) : K) * v ^ 2 := by
    rw [hp₂]
    push_cast
    linear_combination ((q : K) * w - (p : K) * v) * hsum0
  have hpp₂ : (p : K) * (s.map (fun r => r ^ 2)).sum = ((q * (p + q) : ℕ) : K) * w ^ 2 := by
    rw [hp₂]
    push_cast
    linear_combination ((p : K) * v - (q : K) * w) * hsum0
  refine ⟨s.card - 2, by omega, ?_, ?_⟩
  · have hmap0 : s.map (fun r => Polynomial.X - Polynomial.C r) =
        s.map (fun r => Polynomial.X + Polynomial.C ((0 : K) - r)) := by
      refine Multiset.map_congr rfl (fun r _ => ?_)
      rw [zero_sub, map_neg, sub_eq_add_neg]
    rw [hmap0]
    intro h0
    have hf := OMACasasAlveroTwo.coeff_shift_formula s hsum (by omega) 0
    rw [h0, mul_zero] at hf
    have hp₂0 : (s.map (fun r => r ^ 2)).sum = 0 := by
      simp only [zero_pow two_ne_zero, mul_zero, zero_sub] at hf
      exact neg_eq_zero.mp hf.symm
    rw [hp₂0, mul_zero] at hqp₂
    have hne : ((p * (p + q) : ℕ) : K) * v ^ 2 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
        (pow_ne_zero 2 hv0)
    exact hne hqp₂.symm
  · intro z hz hz0 h0
    have hf := OMACasasAlveroTwo.coeff_shift_formula s hsum (by omega) z
    rw [h0, mul_zero] at hf
    rcases hsupp z hz with rfl | rfl | rfl
    · exact hz0 rfl
    · exact OMACasasAlveroTwo.nz_at_root hp1 hq1 (by omega) hv0 hqp₂ hf.symm
    · exact OMACasasAlveroTwo.nz_at_root hq1 hp1 (by omega) hw0
        (by rw [Nat.add_comm q p]; exact hpp₂) hf.symm

import OMAStatements.S_arxiv_2209_04910
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2209.04910`: Roots of `3x² + 1` in a finite field of odd order

Let `q = Fintype.card F` be odd. When `q % 3 ≠ 0`, both `2` and `3` are nonzero in `F` (otherwise
`addOrderOf (1 : F)` would divide `q`). The affine change of variables `ω = (3 * x - 1) / 2`
satisfies `4 * (ω ^ 2 + ω + 1) = 3 * (3 * x ^ 2 + 1)`, so roots of `3 * x ^ 2 + 1 = 0` correspond
to elements of `Fˣ` of multiplicative order `3`.

- If `q % 3 = 2`, then `3` does not divide `Fintype.card Fˣ = q - 1`, so no element of order `3`
  exists by Lagrange's theorem, and hence `3 * x ^ 2 + 1` has no roots in `F`.
- If `q % 3 = 1`, then `3 ∣ q - 1`. Taking a generator `g` of the cyclic group `Fˣ` yields a
  primitive cube root of unity `w = (g ^ ((q - 1) / 3) : F)`, giving the two distinct roots
  `x₁ = (2 * w + 1) / 3` and `-x₁`, and factoring `3 * (x - x₁) * (x + x₁) = 0` shows there are
  no other roots.
-/

namespace OMA.Sub6B55_QuadraticRootsFinField

private lemma two_ne_zero_of_odd_card (F : Type) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : (2 : F) ≠ 0 := by
  intro h2
  have hns : (2 : ℕ) • (1 : F) = 0 := by
    rw [nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    exact h2
  have hdvd2 : addOrderOf (1 : F) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hns
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h1 =>
    one_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have heq2 : addOrderOf (1 : F) = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hdvd2).resolve_left hne1
  have hdvd_card : 2 ∣ Fintype.card F := by
    rw [← heq2]
    exact addOrderOf_dvd_card
  rcases hdvd_card with ⟨k, hk⟩
  omega

private lemma three_ne_zero_of_card_mod_three (F : Type) [Field F] [Fintype F]
    (h3mod : Fintype.card F % 3 ≠ 0) : (3 : F) ≠ 0 := by
  intro h3
  have hns : (3 : ℕ) • (1 : F) = 0 := by
    rw [nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    exact h3
  have hdvd3 : addOrderOf (1 : F) ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero hns
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h1 =>
    one_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have heq3 : addOrderOf (1 : F) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hdvd3).resolve_left hne1
  have hdvd_card : 3 ∣ Fintype.card F := by
    rw [← heq3]
    exact addOrderOf_dvd_card
  rcases hdvd_card with ⟨k, hk⟩
  omega

private lemma main_proof : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F % 2 = 1 →
      (Fintype.card F % 3 = 2 → ∀ x : F, 3 * x ^ 2 + 1 ≠ 0) ∧
      (Fintype.card F % 3 = 1 →
        (Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0)).card = 2) := by
  intro F _ _ _ hodd
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card F hodd
  have hcard_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  constructor
  · intro hmod x hx
    have h3 : (3 : F) ≠ 0 := three_ne_zero_of_card_mod_three F (by omega)
    let ω : F := (3 * x - 1) / 2
    have h2ω : 2 * ω + 1 = 3 * x := by
      have hmul : 2 * ω = 3 * x - 1 := mul_div_cancel₀ (3 * x - 1) h2
      rw [hmul, sub_add_cancel]
    have h4ω : 4 * (ω ^ 2 + ω + 1) = 0 := by
      calc 4 * (ω ^ 2 + ω + 1)
          = (2 * ω + 1) ^ 2 + 3 := by ring
        _ = (3 * x) ^ 2 + 3 := by rw [h2ω]
        _ = 3 * (3 * x ^ 2 + 1) := by ring
        _ = 0 := by rw [hx, mul_zero]
    have h4 : (4 : F) ≠ 0 := by
      have h4eq : (4 : F) = 2 * 2 := by ring
      rw [h4eq]
      exact mul_ne_zero h2 h2
    have hquad : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp h4ω).resolve_left h4
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      rw [h1] at hquad
      have h3eq : (3 : F) = 0 := by
        calc (3 : F) = 1 ^ 2 + 1 + 1 := by ring
          _ = 0 := hquad
      exact h3 h3eq
    have hω_ne_zero : ω ≠ 0 := by
      intro h0
      rw [h0] at hquad
      have h1eq : (1 : F) = 0 := by
        calc (1 : F) = 0 ^ 2 + 0 + 1 := by ring
          _ = 0 := hquad
      exact one_ne_zero h1eq
    have hω_cube : ω ^ 3 = 1 := by
      have hsub : ω ^ 3 - 1 = 0 := by
        calc ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
          _ = 0 := by rw [hquad, mul_zero]
      exact sub_eq_zero.mp hsub
    let u : Fˣ := Units.mk0 ω hω_ne_zero
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact hω_cube
    have hu_ne1 : u ≠ 1 := fun h1 => hω_ne_one (congrArg Units.val h1)
    have hord3 : orderOf u = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3)).resolve_left
        (mt orderOf_eq_one_iff.mp hu_ne1)
    have hdvd : 3 ∣ Fintype.card F - 1 := by
      rw [← hord3, ← Fintype.card_units]
      exact orderOf_dvd_card
    rcases hdvd with ⟨k, hk⟩
    omega
  · intro hmod
    have h3 : (3 : F) ≠ 0 := three_ne_zero_of_card_mod_three F (by omega)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    let m : ℕ := (Fintype.card F - 1) / 3
    have hm3 : 3 * m = Fintype.card F - 1 := by omega
    have hm_pos : 0 < m := by omega
    let u : Fˣ := g ^ m
    have hu3 : u ^ 3 = 1 := by
      change (g ^ m) ^ 3 = 1
      rw [← pow_mul, mul_comm, hm3, ← hord_g, pow_orderOf_eq_one]
    have hu_ne1 : u ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h1
      have hle : orderOf g ≤ m := Nat.le_of_dvd hm_pos hdvd
      omega
    let w : F := (u : F)
    have hw3 : w ^ 3 = 1 := by
      have h := congrArg Units.val hu3
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h
      exact h
    have hw_ne1 : w ≠ 1 := fun h => hu_ne1 (Units.ext h)
    have hquad : w ^ 2 + w + 1 = 0 := by
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
          _ = 0 := by rw [hw3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw_ne1)
    let x₁ : F := (2 * w + 1) / 3
    have hx₁ : 3 * x₁ ^ 2 + 1 = 0 := by
      have h3x : 3 * x₁ = 2 * w + 1 := mul_div_cancel₀ (2 * w + 1) h3
      have hmul : 3 * (3 * x₁ ^ 2 + 1) = 0 := by
        calc 3 * (3 * x₁ ^ 2 + 1)
            = (3 * x₁) ^ 2 + 3 := by ring
          _ = (2 * w + 1) ^ 2 + 3 := by rw [h3x]
          _ = 4 * (w ^ 2 + w + 1) := by ring
          _ = 0 := by rw [hquad, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left h3
    have hx₂ : 3 * (-x₁) ^ 2 + 1 = 0 := by
      rw [neg_sq]
      exact hx₁
    have hne : x₁ ≠ -x₁ := by
      intro heq
      have h2x : 2 * x₁ = 0 := by
        calc 2 * x₁ = x₁ + x₁ := by ring
          _ = x₁ + (-x₁) := by rw [← heq]
          _ = 0 := add_neg_cancel x₁
      have hx0 : x₁ = 0 := (mul_eq_zero.mp h2x).resolve_left h2
      rw [hx0] at hx₁
      have h10 : (1 : F) = 0 := by
        calc (1 : F) = 3 * 0 ^ 2 + 1 := by ring
          _ = 0 := hx₁
      exact one_ne_zero h10
    have hset : Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0) = {x₁, -x₁} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        have hfac : 3 * ((x - x₁) * (x + x₁)) = 0 := by
          calc 3 * ((x - x₁) * (x + x₁))
              = (3 * x ^ 2 + 1) - (3 * x₁ ^ 2 + 1) := by ring
            _ = 0 := by rw [hx, hx₁, sub_self]
        have hprod : (x - x₁) * (x + x₁) = 0 := (mul_eq_zero.mp hfac).resolve_left h3
        rcases mul_eq_zero.mp hprod with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_univ _, hx₁⟩
        · exact ⟨Finset.mem_univ _, hx₂⟩
    rw [hset, Finset.card_pair hne]

end OMA.Sub6B55_QuadraticRootsFinField

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main :=
  OMA.Sub6B55_QuadraticRootsFinField.main_proof

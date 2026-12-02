import OMAStatements.S_arxiv_2109_14852
import Mathlib

-- Credit: @Oceanswave

/-!
# Counterexample to Zhang's Hasse-invariant nonvanishing conjecture (`arxiv-2109.14852`)

For `c = 2`, `d = 5`, `e = 3`, `a = 1`, and `m = 2`, every prime `p = 10k + 3 > 18`
has twist digit `t = 5k + 1`, and both permutations in `Equiv.Perm (Fin 2)` are
admissible with minimum cost `3`. Their factorial denominators satisfy the exact
identity `2 * (k - 1)! * (3k)! = 6 * k! * (3k - 1)!`, so their opposite-sign
summands cancel identically in `ZMod p`, giving `hasse p 5 3 (p * 1 / 2) 2 = 0`.
By Dirichlet's theorem on primes in arithmetic progressions, there are infinitely
many primes `p ≡ 3 [MOD 10]`, refuting the existence of any threshold `B`.
-/

namespace OMA.P_arxiv_2109_14852

open OMA.S_arxiv_2109_14852

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma perm_fin2_cases (τ : Equiv.Perm (Fin 2)) :
    τ = 1 ∨ τ = Equiv.swap 0 1 := by
  have hne : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  rcases fin2_cases (τ 0) with h0 | h0 <;> rcases fin2_cases (τ 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left
    ext i
    rcases fin2_cases i with rfl | rfl <;> simp [h0, h1]
  · right
    ext i
    rcases fin2_cases i with rfl | rfl <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) hne

private lemma gcdA_3_5_mod : Nat.gcdA 3 5 % (5 : ℤ) = 2 := by
  have hbez := Nat.gcd_eq_gcd_ab 3 5
  have hgcd : Nat.gcd 3 5 = 1 := by decide
  rw [hgcd] at hbez
  omega

private lemma hasse_eq_zero (k : ℕ) (hk : 2 ≤ k) :
    hasse (10 * k + 3) 5 3 (5 * k + 1) 2 = 0 := by
  have hgcdA := gcdA_3_5_mod
  have hy00 : y (10 * k + 3) 5 3 (5 * k + 1) 0 0 = 2 := by
    unfold y; push_cast; rw [hgcdA]; omega
  have hy01 : y (10 * k + 3) 5 3 (5 * k + 1) 0 1 = 0 := by
    unfold y; push_cast; rw [hgcdA]; omega
  have hy10 : y (10 * k + 3) 5 3 (5 * k + 1) 1 0 = 3 := by
    unfold y; push_cast; rw [hgcdA]; omega
  have hy11 : y (10 * k + 3) 5 3 (5 * k + 1) 1 1 = 1 := by
    unfold y; push_cast; rw [hgcdA]; omega
  have hx00 : x (10 * k + 3) 5 3 (5 * k + 1) 0 0 = (k : ℤ) - 1 := by
    simp only [x, hy00]; push_cast; omega
  have hx01 : x (10 * k + 3) 5 3 (5 * k + 1) 0 1 = (k : ℤ) := by
    simp only [x, hy01]; push_cast; omega
  have hx10 : x (10 * k + 3) 5 3 (5 * k + 1) 1 0 = 3 * (k : ℤ) - 1 := by
    simp only [x, hy10]; push_cast; omega
  have hx11 : x (10 * k + 3) 5 3 (5 * k + 1) 1 1 = 3 * (k : ℤ) := by
    simp only [x, hy11]; push_cast; omega
  have hcost1 : cost (10 * k + 3) 5 3 (5 * k + 1) (1 : Equiv.Perm (Fin 2)) = 3 := by
    simp only [cost, Fin.sum_univ_two, Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one, hy00, hy11]
    omega
  have hcost2 : cost (10 * k + 3) 5 3 (5 * k + 1) (Equiv.swap (0 : Fin 2) 1) = 3 := by
    simp only [cost, Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Fin.val_zero, Fin.val_one, hy01, hy10]
    omega
  have hadm : ∀ τ : Equiv.Perm (Fin 2), admissible (10 * k + 3) 5 3 (5 * k + 1) τ := by
    intro τ
    constructor
    · intro σ
      rcases perm_fin2_cases τ with rfl | rfl <;> rcases perm_fin2_cases σ with rfl | rfl <;>
        simp only [hcost1, hcost2, le_refl]
    · intro i
      rcases perm_fin2_cases τ with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
      · simp only [Equiv.Perm.one_apply, Fin.val_zero, hx00]; omega
      · simp only [Equiv.Perm.one_apply, Fin.val_one, hx11]; omega
      · simp only [Equiv.swap_apply_left, Fin.val_zero, Fin.val_one, hx01]; omega
      · simp only [Equiv.swap_apply_right, Fin.val_zero, Fin.val_one, hx10]; omega
  have hne_perm : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp at h0
  have hfilt : ∀ {_ : DecidablePred (admissible (10 * k + 3) 5 3 (5 * k + 1) (m := 2))},
      Finset.univ.filter (admissible (10 * k + 3) 5 3 (5 * k + 1) (m := 2)) =
        {1, Equiv.swap (0 : Fin 2) 1} := by
    intro _
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun _ => perm_fin2_cases τ, fun _ => hadm τ⟩
  unfold hasse
  rw [hfilt, Finset.sum_pair hne_perm]
  unfold summand
  rw [map_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.val_zero, Fin.val_one, hx00, hx11, hx01, hx10, hy00, hy11, hy01, hy10]
  have htn1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have htn2 : (3 * (k : ℤ)).toNat = 3 * k := by omega
  have htn3 : (k : ℤ).toNat = k := by omega
  have htn4 : (3 * (k : ℤ) - 1).toNat = 3 * k - 1 := by omega
  have hy2 : (2 : ℤ).toNat = 2 := rfl
  have hy1 : (1 : ℤ).toNat = 1 := rfl
  have hy0 : (0 : ℤ).toNat = 0 := rfl
  have hy3 : (3 : ℤ).toNat = 3 := rfl
  rw [htn1, htn2, htn3, htn4, hy2, hy1, hy0, hy3]
  have hfac : ((k - 1).factorial * Nat.factorial 2) * ((3 * k).factorial * Nat.factorial 1) =
      (k.factorial * Nat.factorial 0) * ((3 * k - 1).factorial * Nat.factorial 3) := by
    have h1 : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (3 * k) * (3 * k - 1).factorial = (3 * k).factorial :=
      Nat.mul_factorial_pred (by omega)
    have hf0 : Nat.factorial 0 = 1 := rfl
    have hf1 : Nat.factorial 1 = 1 := rfl
    have hf2 : Nat.factorial 2 = 2 := rfl
    have hf3 : Nat.factorial 3 = 6 := rfl
    rw [← h1, ← h2, hf0, hf1, hf2, hf3]
    ring
  rw [hfac, add_neg_cancel]

end OMA.P_arxiv_2109_14852

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_14852.main) := by
  intro hmain
  obtain ⟨B, hB⟩ := hmain 2 5 (by decide) (by decide)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 18) (q := 10) (a := 3) (by decide) (by decide)
  have hp10 : p % 10 = 3 := by simpa [Nat.ModEq] using hp_mod
  have hpB : B < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp18 : 18 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hp_cop : p.Coprime (2 * 5) :=
    Nat.coprime_of_mul_modEq_one 7 (by change (p * 7) % (2 * 5) = 1 % (2 * 5); omega)
  have hne := hB p hpB hp_prime hp_cop 3 (by decide) (by decide) (by decide) (by omega)
    1 (by decide) (by decide) 2 (by decide) (by decide)
  obtain ⟨k, hpk⟩ : ∃ k : ℕ, p = 10 * k + 3 := ⟨p / 10, by omega⟩
  have hk : 2 ≤ k := by omega
  have ht : (10 * k + 3) * 1 / 2 = 5 * k + 1 := by omega
  subst hpk
  rw [ht] at hne
  exact hne (OMA.P_arxiv_2109_14852.hasse_eq_zero k hk)

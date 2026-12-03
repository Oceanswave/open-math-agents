import OMAStatements.S_mo_481790
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-481790`: Mixing on a path without holding

1. **Lower bound on total variation distance:** For every `n ≥ 2`, `transition n` is a nonnegative
   row-stochastic bipartite transition matrix whose `t`-th power puts mass `0` on vertices whose
   parity differs from `t % 2`. Decomposing each vertex degree as `(if 0 < j then 1 else 0) +
   (if j + 1 < n then 1 else 0)` shows that `stationary n` assigns mass `1 / 2` to each parity
   class. Splitting the `L¹` sum by parity gives total variation sum at least `1 / 2 + 1 / 2 = 1`.

2. **Two-step `L²` upper bound for `n ≥ 21`:** Every interior vertex has degree `2` and no vertex
   is adjacent to both endpoints, so every entry of `(transition n) ^ 2` is at most
   `1 / 2 + (1 / 2) * (1 / 2) = 3 / 4`. Thus `ν = μ ᵥ* (transition n) ^ 2` satisfies `ν j ≤ 3 / 4`
   and `∑ ν j ^ 2 ≤ 3 / 4`, while `stationary n j ≤ 1 / (n - 1) ≤ 1 / 20` gives
   `∑ (stationary n j) ^ 2 ≤ 1 / 20`. Since `ν j, stationary n j ≥ 0`,
   `∑ (ν j - stationary n j) ^ 2 ≤ 3 / 4 + 1 / 20 = 4 / 5 < (9 / 10) ^ 2`.
-/

namespace OMA.Mo481790Proof

open scoped BigOperators Matrix
open OMA.S_mo_481790

private lemma degree_pos (n : ℕ) (i : Fin n) : 0 < degree n i := by
  unfold degree
  split_ifs <;> norm_num

private lemma degree_ge_one (n : ℕ) (i : Fin n) : 1 ≤ degree n i := by
  unfold degree
  split_ifs <;> norm_num

private lemma degree_le_two (n : ℕ) (i : Fin n) : degree n i ≤ 2 := by
  unfold degree
  split_ifs <;> norm_num

private lemma transition_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ transition n i j := by
  unfold transition
  split_ifs
  · exact inv_nonneg.mpr (le_of_lt (degree_pos n i))
  · exact le_rfl

private lemma transition_le_one (n : ℕ) (i j : Fin n) : transition n i j ≤ 1 := by
  unfold transition
  split_ifs
  · exact inv_le_one_of_one_le₀ (degree_ge_one n i)
  · norm_num

private lemma transition_row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, transition n i j = 1 := by
  by_cases h0 : i.val = 0
  · have hdeg : degree n i = 1 := by simp [degree, h0]
    let j1 : Fin n := ⟨1, by omega⟩
    rw [Finset.sum_eq_single j1]
    · simp only [transition, j1, h0, hdeg]
      norm_num
    · intro j _ hj
      have hval : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp only [transition, h0]
      rw [if_neg (by omega)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · by_cases hlast : i.val + 1 = n
    · have hdeg : degree n i = 1 := by simp [degree, hlast]
      let j0 : Fin n := ⟨n - 2, by omega⟩
      rw [Finset.sum_eq_single j0]
      · simp only [transition, j0, hdeg]
        rw [if_pos (by omega), inv_one]
      · intro j _ hj
        have hval : j.val ≠ n - 2 := fun h => hj (Fin.ext h)
        simp only [transition]
        rw [if_neg (by omega)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hdeg : degree n i = 2 := by simp [degree, h0, hlast]
      have hsplit : ∀ j : Fin n, transition n i j =
          (if i.val + 1 = j.val then (2 : ℝ)⁻¹ else 0) +
          (if j.val + 1 = i.val then (2 : ℝ)⁻¹ else 0) := by
        intro j
        simp only [transition, hdeg]
        split_ifs <;> first | omega | norm_num
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      let jR : Fin n := ⟨i.val + 1, by omega⟩
      let jL : Fin n := ⟨i.val - 1, by omega⟩
      have hR : ∑ j : Fin n, (if i.val + 1 = j.val then (2 : ℝ)⁻¹ else 0) = 2⁻¹ := by
        rw [Finset.sum_eq_single jR]
        · simp [jR]
        · intro j _ hj
          have hval : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
          rw [if_neg (by omega)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hL : ∑ j : Fin n, (if j.val + 1 = i.val then (2 : ℝ)⁻¹ else 0) = 2⁻¹ := by
        rw [Finset.sum_eq_single jL]
        · simp only [jL]
          rw [if_pos (by omega)]
        · intro j _ hj
          have hval : j.val ≠ i.val - 1 := fun h => hj (Fin.ext h)
          rw [if_neg (by omega)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hR, hL]
      norm_num

private lemma transition_pow_nonneg (n t : ℕ) (i j : Fin n) :
    0 ≤ ((transition n) ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (transition_nonneg n k j)

private lemma transition_pow_row_sum {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (i : Fin n) :
    ∑ j : Fin n, ((transition n) ^ t) i j = 1 := by
  induction t generalizing i with
  | zero =>
    simp [pow_zero, Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ j : Fin n, ((transition n) ^ t) i k * transition n k j
        = ∑ k : Fin n, ((transition n) ^ t) i k * ∑ j : Fin n, transition n k j := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin n, ((transition n) ^ t) i k := by
            refine Finset.sum_congr rfl fun k _ => by rw [transition_row_sum hn k, mul_one]
      _ = 1 := ih i

private lemma transition_pow_parity (n t : ℕ) (i j : Fin n)
    (hpar : (i.val + j.val) % 2 ≠ t % 2) :
    ((transition n) ^ t) i j = 0 := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hne : i ≠ j := by
      intro h
      subst h
      omega
    exact if_neg hne
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hadj : k.val + 1 = j.val ∨ j.val + 1 = k.val
    · have hk : (i.val + k.val) % 2 ≠ t % 2 := by omega
      rw [ih i k hk, zero_mul]
    · simp only [transition, if_neg hadj, mul_zero]

private lemma stationary_nonneg {n : ℕ} (i : Fin n) : 0 ≤ stationary n i := by
  unfold stationary
  exact div_nonneg (le_of_lt (degree_pos n i)) (by positivity)

private lemma sum_degree_parity {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : r < 2) :
    ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val % 2 = r), degree n j =
      ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdeg_split : ∀ j : Fin (m + 1), degree (m + 1) j =
      (if j.val + 1 < m + 1 then (1 : ℝ) else 0) + (if 0 < j.val then 1 else 0) := by
    intro j
    unfold degree
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_filter]
  have hterm : ∀ j : Fin (m + 1),
      (if j.val % 2 = r then degree (m + 1) j else 0) =
      (if j.val % 2 = r ∧ j.val + 1 < m + 1 then (1 : ℝ) else 0) +
      (if j.val % 2 = r ∧ 0 < j.val then (1 : ℝ) else 0) := by
    intro j
    rw [hdeg_split j]
    split_ifs <;> first | tauto | norm_num
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (m + 1), (if j.val % 2 = r ∧ j.val + 1 < m + 1 then (1 : ℝ) else 0) =
      ∑ e : Fin m, (if e.val % 2 = r then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (if (Fin.last m).val % 2 = r ∧ (Fin.last m).val + 1 < m + 1 then (1 : ℝ) else 0) = 0 := by
      rw [if_neg (by simp)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  have h2 : ∑ j : Fin (m + 1), (if j.val % 2 = r ∧ 0 < j.val then (1 : ℝ) else 0) =
      ∑ e : Fin m, (if (e.val + 1) % 2 = r then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_succ]
    have hzero : (if (0 : Fin (m + 1)).val % 2 = r ∧ 0 < (0 : Fin (m + 1)).val then (1 : ℝ) else 0) = 0 := by
      rw [if_neg (by simp)]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hpair : ∀ e : Fin m,
      (if e.val % 2 = r then (1 : ℝ) else 0) + (if (e.val + 1) % 2 = r then 1 else 0) = 1 := by
    intro e
    split_ifs <;> first | omega | norm_num
  simp_rw [hpair]
  simp

private lemma sum_stationary_parity {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : r < 2) :
    ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val % 2 = r), stationary n j =
      (1 / 2 : ℝ) := by
  have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  simp only [stationary, ← Finset.sum_div, sum_degree_parity hn hr]
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  ring

private lemma sum_stationary_univ {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin n, stationary n j = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val % 2 = 0)]
  have hodd : (Finset.univ : Finset (Fin n)).filter (fun j => ¬ j.val % 2 = 0) =
      Finset.univ.filter (fun j => j.val % 2 = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hodd, sum_stationary_parity hn (by omega), sum_stationary_parity hn (by omega)]
  norm_num

private lemma transition_sq_le {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    ((transition n) ^ 2) i j ≤ 3 / 4 := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨n - 1, by omega⟩
  have hene : e0 ≠ e1 := by
    intro h
    have := congr_arg Fin.val h
    dsimp [e0, e1] at this
    omega
  have hterm : ∀ k : Fin n, transition n i k * transition n k j ≤
      (1 / 2 : ℝ) * transition n i k +
      (if k = e0 then (1 / 2 : ℝ) * transition n i e0 else 0) +
      (if k = e1 then (1 / 2 : ℝ) * transition n i e1 else 0) := by
    intro k
    have hnn := transition_nonneg n i k
    by_cases hk0 : k = e0
    · subst hk0
      rw [if_pos rfl, if_neg hene, add_zero]
      have hle1 := transition_le_one n e0 j
      linarith [mul_le_mul_of_nonneg_left hle1 hnn]
    · by_cases hk1 : k = e1
      · subst hk1
        rw [if_neg hene.symm, if_pos rfl, add_zero]
        have hle1 := transition_le_one n e1 j
        linarith [mul_le_mul_of_nonneg_left hle1 hnn]
      · rw [if_neg hk0, if_neg hk1, add_zero, add_zero]
        have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext (by dsimp only [e0]; omega))
        have hk1' : k.val + 1 ≠ n := fun h => hk1 (Fin.ext (by dsimp only [e1]; omega))
        have hdeg : degree n k = 2 := by simp [degree, hk0', hk1']
        have hkj : transition n k j ≤ 1 / 2 := by
          unfold transition
          rw [hdeg]
          split_ifs <;> norm_num
        linarith [mul_le_mul_of_nonneg_left hkj hnn]
  rw [sq, Matrix.mul_apply]
  have hsum_le : ∑ k : Fin n, transition n i k * transition n k j ≤
      ∑ k : Fin n, ((1 / 2 : ℝ) * transition n i k +
        (if k = e0 then (1 / 2 : ℝ) * transition n i e0 else 0) +
        (if k = e1 then (1 / 2 : ℝ) * transition n i e1 else 0)) :=
    Finset.sum_le_sum fun k _ => hterm k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    transition_row_sum (by omega : 2 ≤ n) i, mul_one,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)] at hsum_le
  have hend : transition n i e0 + transition n i e1 ≤ 1 / 2 := by
    by_cases hi1 : i.val = 1
    · have hdeg : degree n i = 2 := by simp only [degree]; rw [if_neg (by omega)]
      have h0 : transition n i e0 = 1 / 2 := by
        simp only [transition, e0, hdeg, hi1]
        norm_num
      have h1 : transition n i e1 = 0 := by
        simp only [transition, e1, hi1]
        rw [if_neg (by omega)]
      rw [h0, h1, add_zero]
    · by_cases hi2 : i.val + 2 = n
      · have hdeg : degree n i = 2 := by simp only [degree]; rw [if_neg (by omega)]
        have h0 : transition n i e0 = 0 := by
          simp only [transition, e0]
          rw [if_neg (by omega)]
        have h1 : transition n i e1 = 1 / 2 := by
          simp only [transition, e1, hdeg]
          rw [if_pos (by omega)]
          norm_num
        rw [h0, h1, zero_add]
      · have h0 : transition n i e0 = 0 := by
          simp only [transition, e0]
          rw [if_neg (by omega)]
        have h1 : transition n i e1 = 0 := by
          simp only [transition, e1]
          rw [if_neg (by omega)]
        rw [h0, h1]
        norm_num
  linarith

end OMA.Mo481790Proof

open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := by
  refine ⟨?_, ?_⟩
  · intro n hn t
    let p : Fin n → ℝ := fun j => ((OMA.S_mo_481790.transition n) ^ t) ⟨0, by omega⟩ j
    let π : Fin n → ℝ := OMA.S_mo_481790.stationary n
    have hp_zero : ∀ j : Fin n, j.val % 2 ≠ t % 2 → p j = 0 := by
      intro j hj
      exact OMA.Mo481790Proof.transition_pow_parity n t ⟨0, by omega⟩ j (by simpa using hj)
    have hp_sum : ∑ j : Fin n, p j = 1 :=
      OMA.Mo481790Proof.transition_pow_row_sum hn t ⟨0, by omega⟩
    let Ssame := (Finset.univ : Finset (Fin n)).filter (fun j => j.val % 2 = t % 2)
    let Sopp := (Finset.univ : Finset (Fin n)).filter (fun j => ¬ j.val % 2 = t % 2)
    have hsplit : ∑ j : Fin n, |p j - π j| =
        (∑ j ∈ Ssame, |p j - π j|) + (∑ j ∈ Sopp, |p j - π j|) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n => j.val % 2 = t % 2) (fun j => |p j - π j|)).symm
    have hpsame : ∑ j ∈ Ssame, p j = 1 := by
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n => j.val % 2 = t % 2) (f := p)
      have hopp0 : ∑ j ∈ Sopp, p j = 0 :=
        Finset.sum_eq_zero fun j hj => hp_zero j (Finset.mem_filter.mp hj).2
      linarith
    have hπsame : ∑ j ∈ Ssame, π j = 1 / 2 :=
      OMA.Mo481790Proof.sum_stationary_parity hn (Nat.mod_lt t (by omega))
    have hSopp_eq : Sopp = (Finset.univ : Finset (Fin n)).filter (fun j => j.val % 2 = 1 - t % 2) := by
      ext j
      simp only [Sopp, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hπopp : ∑ j ∈ Sopp, π j = 1 / 2 := by
      rw [hSopp_eq]
      exact OMA.Mo481790Proof.sum_stationary_parity hn (by omega)
    have hlow1 : 1 / 2 ≤ ∑ j ∈ Ssame, |p j - π j| := by
      have hle : ∑ j ∈ Ssame, (p j - π j) ≤ ∑ j ∈ Ssame, |p j - π j| :=
        Finset.sum_le_sum fun j _ => le_abs_self _
      rw [Finset.sum_sub_distrib, hpsame, hπsame] at hle
      linarith
    have hlow2 : ∑ j ∈ Sopp, |p j - π j| = 1 / 2 := by
      have heq : ∑ j ∈ Sopp, |p j - π j| = ∑ j ∈ Sopp, π j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hp_zero j (Finset.mem_filter.mp hj).2, zero_sub, abs_neg,
          abs_of_nonneg (OMA.Mo481790Proof.stationary_nonneg j)]
      rw [heq, hπopp]
    linarith
  · intro n hn μ hμ
    let ν : Fin n → ℝ := μ ᵥ* (OMA.S_mo_481790.transition n) ^ 2
    let π : Fin n → ℝ := OMA.S_mo_481790.stationary n
    have hν_nonneg : ∀ j : Fin n, 0 ≤ ν j := by
      intro j
      simp only [ν, Matrix.vecMul_apply_eq_sum]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hμ.1 i) (OMA.Mo481790Proof.transition_pow_nonneg n 2 i j)
    have hν_sum : ∑ j : Fin n, ν j = 1 := by
      simp_rw [ν, Matrix.vecMul_apply_eq_sum]
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ j : Fin n, μ i * ((OMA.S_mo_481790.transition n) ^ 2) i j
          = ∑ i : Fin n, μ i * ∑ j : Fin n, ((OMA.S_mo_481790.transition n) ^ 2) i j := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin n, μ i := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [OMA.Mo481790Proof.transition_pow_row_sum (by omega) 2 i, mul_one]
        _ = 1 := hμ.2
    have hν_le : ∀ j : Fin n, ν j ≤ 3 / 4 := by
      intro j
      simp only [ν, Matrix.vecMul_apply_eq_sum]
      calc ∑ i : Fin n, μ i * ((OMA.S_mo_481790.transition n) ^ 2) i j
          ≤ ∑ i : Fin n, μ i * (3 / 4 : ℝ) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (OMA.Mo481790Proof.transition_sq_le (by omega) i j) (hμ.1 i)
        _ = (∑ i : Fin n, μ i) * (3 / 4 : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = 3 / 4 := by rw [hμ.2, one_mul]
    have hν_sq : ∑ j : Fin n, (ν j) ^ 2 ≤ 3 / 4 := by
      calc ∑ j : Fin n, (ν j) ^ 2
          ≤ ∑ j : Fin n, (3 / 4 : ℝ) * ν j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hν_le j) (hν_nonneg j)
        _ = (3 / 4 : ℝ) * ∑ j : Fin n, ν j := (Finset.mul_sum _ _ _).symm
        _ = 3 / 4 := by rw [hν_sum, mul_one]
    have hπ_le : ∀ j : Fin n, π j ≤ 1 / 20 := by
      intro j
      have hd : OMA.S_mo_481790.degree n j ≤ 2 := OMA.Mo481790Proof.degree_le_two n j
      have h20 : (20 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have : 20 ≤ n - 1 := by omega
        exact_mod_cast this
      have hden_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by linarith
      dsimp only [π, OMA.S_mo_481790.stationary]
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 20)]
      linarith
    have hπ_sq : ∑ j : Fin n, (π j) ^ 2 ≤ 1 / 20 := by
      calc ∑ j : Fin n, (π j) ^ 2
          ≤ ∑ j : Fin n, (1 / 20 : ℝ) * π j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hπ_le j) (OMA.Mo481790Proof.stationary_nonneg j)
        _ = (1 / 20 : ℝ) * ∑ j : Fin n, π j := (Finset.mul_sum _ _ _).symm
        _ = 1 / 20 := by rw [OMA.Mo481790Proof.sum_stationary_univ (by omega), mul_one]
    have hsub_le : ∑ j : Fin n, (ν j - π j) ^ 2 ≤ (∑ j : Fin n, (ν j) ^ 2) + ∑ j : Fin n, (π j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hprod : 0 ≤ ν j * π j := mul_nonneg (hν_nonneg j) (OMA.Mo481790Proof.stationary_nonneg j)
      nlinarith
    calc ∑ j : Fin n, (ν j - π j) ^ 2
        ≤ (∑ j : Fin n, (ν j) ^ 2) + ∑ j : Fin n, (π j) ^ 2 := hsub_le
      _ ≤ 3 / 4 + 1 / 20 := add_le_add hν_sq hπ_sq
      _ < (9 / 10 : ℝ) ^ 2 := by norm_num

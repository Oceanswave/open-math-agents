import OMAStatements.S_mo_88382
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-88382`: Waiting for a total number of valid coupons with individual caps

We establish the dynamic programming identity `drawMean p k d = value p k d` for all `k : ℕ`
and cap vectors `d : I → ℕ` by induction on `k`. Splitting each length-`(t + 1)` iid word by its
first draw `a : I` yields the linear recurrence
`stepSum p (k + 1) d (t + 1) = rejected p d * stepSum p (k + 1) d t + B t` with `stepSum ... 0 = 1`.
Unrolling this recurrence in `ℝ≥0∞` and applying Tonelli's theorem (`ENNReal.tsum_comm`) together
with `ENNReal.tsum_geometric` gives the exact recursion unconditionally (including when
`rejected p d = 1` or `value = ∞`). Finally, induction on `k` characterizes finiteness
`value p k d ≠ ∞ ↔ k ≤ capacity p d`.
-/

open OMA.S_mo_88382
open Finset
open scoped BigOperators ENNReal

private noncomputable def stepSum {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin t → I, if (∑ i, min (d i) (hits w i)) < k then ∏ j, p (w j) else 0

private lemma hits_cons {I : Type*} [DecidableEq I] {t : ℕ}
    (a : I) (w : Fin t → I) (i : I) :
    hits (Fin.cons a w) i = (if a = i then 1 else 0) + hits w i := by
  unfold hits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma capped_cons_zero {I : Type*} [Fintype I] [DecidableEq I] {t : ℕ}
    (d : I → ℕ) (a : I) (ha : d a = 0) (w : Fin t → I) :
    (∑ i, min (d i) (hits (Fin.cons a w) i)) = ∑ i, min (d i) (hits w i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hits_cons]
  by_cases h : a = i
  · subst h
    simp [ha]
  · simp [h]

private lemma capped_cons_pos {I : Type*} [Fintype I] [DecidableEq I] {t : ℕ}
    (d : I → ℕ) (a : I) (ha : d a ≠ 0) (w : Fin t → I) :
    (∑ i, min (d i) (hits (Fin.cons a w) i)) =
      (∑ i, min (takeOne d a i) (hits w i)) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun i => min (d i) (hits (Fin.cons a w) i))
        (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ (fun i => min (takeOne d a i) (hits w i))
        (Finset.mem_univ a)]
  have hhead : min (d a) (hits (Fin.cons a w) a) = min (takeOne d a a) (hits w a) + 1 := by
    rw [hits_cons, if_pos rfl, takeOne, Function.update_self]
    omega
  have hrest :
      ∑ i ∈ Finset.univ.erase a, min (d i) (hits (Fin.cons a w) i) =
      ∑ i ∈ Finset.univ.erase a, min (takeOne d a i) (hits w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := Finset.ne_of_mem_erase hi
    rw [hits_cons, if_neg hne.symm, Nat.zero_add, takeOne, Function.update_of_ne hne]
  rw [hhead, hrest, add_right_comm]

private lemma stepSum_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    stepSum p (k + 1) d 0 = 1 := by
  unfold stepSum
  rw [Fintype.sum_unique]
  have h0 : ∑ i : I, min (d i) (hits (default : Fin 0 → I) i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [hits]
  rw [h0, if_pos (Nat.zero_lt_succ k)]
  simp

private lemma stepSum_succ {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) :
    stepSum p (k + 1) d (t + 1) =
      rejected p d * stepSum p (k + 1) d t +
      ∑ a : I, if d a = 0 then 0 else p a * stepSum p k (takeOne d a) t := by
  unfold stepSum
  rw [(Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => I)) _ _ (fun _ => rfl)).symm]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : I,
      (∑ w : Fin t → I,
        if (∑ i, min (d i) (hits (Fin.cons a w) i)) < k + 1 then
          ∏ j : Fin (t + 1), p ((Fin.cons a w : Fin (t + 1) → I) j)
        else 0) =
      (if d a = 0 then p a else 0) * stepSum p (k + 1) d t +
      (if d a = 0 then 0 else p a * stepSum p k (takeOne d a) t) := by
    intro a
    by_cases ha : d a = 0
    · rw [if_pos ha, if_pos ha, add_zero]
      unfold stepSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [capped_cons_zero d a ha w, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> simp
    · rw [if_neg ha, if_neg ha, zero_mul, zero_add]
      unfold stepSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [capped_cons_pos d a ha w, Nat.succ_lt_succ_iff, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> simp
  have hconv : ∀ a : I,
      (∑ w : Fin t → I,
        if (∑ i, min (d i) (hits ((Fin.consEquiv (fun _ : Fin (t + 1) => I)) (a, w)) i)) < k + 1
        then ∏ j : Fin (t + 1), p ((Fin.consEquiv (fun _ : Fin (t + 1) => I)) (a, w) j)
        else 0) =
      (if d a = 0 then p a else 0) * stepSum p (k + 1) d t +
      (if d a = 0 then 0 else p a * stepSum p k (takeOne d a) t) := fun a => hterm a
  simp_rw [hconv]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

private lemma linear_rec_unroll (q : ℝ≥0∞) (S B : ℕ → ℝ≥0∞)
    (h0 : S 0 = 1) (hsucc : ∀ t, S (t + 1) = q * S t + B t) (t : ℕ) :
    S t = q ^ t + ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j := by
  induction t with
  | zero =>
    simp [h0]
  | succ t ih =>
    calc S (t + 1)
        = q * (q ^ t + ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j) + B t := by rw [hsucc t, ih]
      _ = q ^ (t + 1) + ((∑ j ∈ Finset.range t, q * (q ^ (t - 1 - j) * B j)) + B t) := by
            rw [mul_add, ← pow_succ', Finset.mul_sum, add_assoc]
      _ = q ^ (t + 1) + ((∑ j ∈ Finset.range t, q ^ (t + 1 - 1 - j) * B j) +
            q ^ (t + 1 - 1 - t) * B t) := by
            congr 1
            have hlast : q ^ (t + 1 - 1 - t) * B t = B t := by simp
            rw [hlast]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < t := Finset.mem_range.mp hj
            rw [← mul_assoc, ← pow_succ']
            have hexp : t - 1 - j + 1 = t + 1 - 1 - j := by omega
            rw [hexp]
      _ = q ^ (t + 1) + ∑ j ∈ Finset.range (t + 1), q ^ (t + 1 - 1 - j) * B j := by
            rw [Finset.sum_range_succ]

private lemma tsum_of_linear_rec (q : ℝ≥0∞) (S B : ℕ → ℝ≥0∞)
    (h0 : S 0 = 1) (hsucc : ∀ t, S (t + 1) = q * S t + B t) :
    ∑' t : ℕ, S t = (1 - q)⁻¹ * (1 + ∑' j : ℕ, B j) := by
  have hunroll : (fun t => S t) =
      fun t => q ^ t + ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j :=
    funext (linear_rec_unroll q S B h0 hsucc)
  rw [hunroll, ENNReal.tsum_add]
  have hconv :
      (∑' t : ℕ, ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j) =
      (∑' m : ℕ, q ^ m) * (∑' j : ℕ, B j) := by
    have hfin : ∀ t : ℕ,
        (∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j) =
        ∑' j : ℕ, if j < t then q ^ (t - 1 - j) * B j else 0 := by
      intro t
      rw [tsum_eq_sum (s := Finset.range t)]
      · refine Finset.sum_congr rfl fun j hj => (if_pos (Finset.mem_range.mp hj)).symm
      · intro j hj
        exact if_neg (fun hlt => hj (Finset.mem_range.mpr hlt))
    simp_rw [hfin]
    rw [ENNReal.tsum_comm]
    have hinner : ∀ j : ℕ,
        (∑' t : ℕ, if j < t then q ^ (t - 1 - j) * B j else 0) =
        (∑' m : ℕ, q ^ m) * B j := by
      intro j
      have hsplit :
          (∑ i ∈ Finset.range (j + 1), if j < i then q ^ (i - 1 - j) * B j else 0) +
          (∑' m : ℕ, if j < m + (j + 1) then q ^ (m + (j + 1) - 1 - j) * B j else 0) =
          ∑' t : ℕ, if j < t then q ^ (t - 1 - j) * B j else 0 :=
        Summable.sum_add_tsum_nat_add'
          (f := fun t : ℕ => if j < t then q ^ (t - 1 - j) * B j else 0)
          (k := j + 1) ENNReal.summable
      rw [← hsplit]
      have hpre : ∑ i ∈ Finset.range (j + 1),
          (if j < i then q ^ (i - 1 - j) * B j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hle : ¬ j < i := by
          have := Finset.mem_range.mp hi
          omega
        exact if_neg hle
      rw [hpre, zero_add]
      have hsimp : (fun m : ℕ =>
          if j < m + (j + 1) then q ^ (m + (j + 1) - 1 - j) * B j else 0) =
          fun m : ℕ => q ^ m * B j := by
        funext m
        rw [if_pos (by omega), show m + (j + 1) - 1 - j = m by omega]
      rw [hsimp, ENNReal.tsum_mul_right]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_left]
  rw [hconv, ENNReal.tsum_geometric, mul_add, mul_one]

private lemma ennreal_tsum_finset_sum {α β : Type*} (s : Finset α) (f : α → β → ℝ≥0∞) :
    ∑' b : β, ∑ a ∈ s, f a b = ∑ a ∈ s, ∑' b : β, f a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ENNReal.tsum_add, ih]

private lemma drawMean_eq_value {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p k d = value p k d := by
  induction k generalizing d with
  | zero =>
    unfold drawMean value
    simp
  | succ k ih =>
    change (∑' t : ℕ, stepSum p (k + 1) d t) = value p (k + 1) d
    rw [tsum_of_linear_rec (rejected p d) (stepSum p (k + 1) d)
      (fun t => ∑ a : I, if d a = 0 then 0 else p a * stepSum p k (takeOne d a) t)
      (stepSum_zero p k d) (stepSum_succ p k d)]
    unfold value
    congr 2
    rw [ennreal_tsum_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : d a = 0
    · simp [ha]
    · simp only [if_neg ha, ENNReal.tsum_mul_left]
      rw [← ih (takeOne d a)]
      rfl

private lemma capacity_takeOne {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0∞) (d : I → ℕ) (a : I) (hd : d a ≠ 0) (hp : p a ≠ 0) :
    capacity p (takeOne d a) + 1 = capacity p d := by
  unfold capacity
  rw [← Finset.add_sum_erase Finset.univ (fun i => if p i = 0 then 0 else takeOne d a i)
        (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ (fun i => if p i = 0 then 0 else d i)
        (Finset.mem_univ a)]
  have hhead : (if p a = 0 then 0 else takeOne d a a) + 1 =
      (if p a = 0 then 0 else d a) := by
    rw [if_neg hp, if_neg hp, takeOne, Function.update_self]
    omega
  have hrest :
      ∑ i ∈ Finset.univ.erase a, (if p i = 0 then 0 else takeOne d a i) =
      ∑ i ∈ Finset.univ.erase a, (if p i = 0 then 0 else d i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [takeOne, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, add_right_comm, hhead]

private lemma finset_sum_ne_top_iff {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∑ a ∈ s, f a) ≠ ∞ ↔ ∀ a ∈ s, f a ≠ ∞ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, ENNReal.add_eq_top, not_or, ← ne_eq, ← ne_eq, ih]
    simp

private lemma value_ne_top_iff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0∞) (hsum : (∑ i, p i) = 1) (k : ℕ) (d : I → ℕ) :
    value p k d ≠ ∞ ↔ k ≤ capacity p d := by
  have hp_ne_top : ∀ i : I, p i ≠ ∞ := by
    intro i
    have hle : p i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  induction k generalizing d with
  | zero =>
    simp [value]
  | succ k ih =>
    unfold value
    set A : ℝ≥0∞ := ∑ i : I, if d i = 0 then 0 else p i
    set S : ℝ≥0∞ := ∑ i : I, if d i = 0 then 0 else p i * value p k (takeOne d i)
    have hRA : A + rejected p d = 1 := by
      rw [← hsum]
      unfold rejected
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : d i = 0 <;> simp [hi]
    have hR_ne_top : rejected p d ≠ ∞ := by
      have hle : rejected p d ≤ 1 := by
        rw [← hRA]
        exact le_add_self
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hA_ne_top : A ≠ ∞ := by
      have hle : A ≤ 1 := by
        rw [← hRA]
        exact le_self_add
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hsub : 1 - rejected p d = A := (ENNReal.eq_sub_of_add_eq hR_ne_top hRA).symm
    rw [hsub]
    have h1S_ne_zero : (1 : ℝ≥0∞) + S ≠ 0 := by simp
    have hAinv_ne_zero : A⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hA_ne_top
    have hmul : A⁻¹ * (1 + S) ≠ ∞ ↔ A ≠ 0 ∧ S ≠ ∞ := by
      constructor
      · intro h
        constructor
        · intro hA0
          apply h
          rw [ENNReal.mul_eq_top]
          exact Or.inr ⟨ENNReal.inv_eq_top.mpr hA0, h1S_ne_zero⟩
        · intro hStop
          apply h
          rw [ENNReal.mul_eq_top]
          exact Or.inl ⟨hAinv_ne_zero, ENNReal.add_eq_top.mpr (Or.inr hStop)⟩
      · rintro ⟨hA0, hStop⟩ htop
        rw [ENNReal.mul_eq_top] at htop
        rcases htop with ⟨_, h1Stop⟩ | ⟨hAinvtop, _⟩
        · rcases ENNReal.add_eq_top.mp h1Stop with h1 | hS'
          · exact ENNReal.one_ne_top h1
          · exact hStop hS'
        · exact hA0 (ENNReal.inv_eq_top.mp hAinvtop)
    rw [hmul]
    have hA_iff : A ≠ 0 ↔ ∃ i : I, d i ≠ 0 ∧ p i ≠ 0 := by
      rw [ne_eq, Finset.sum_eq_zero_iff]
      push Not
      constructor
      · rintro ⟨i, _, hi⟩
        by_cases hdi : d i = 0
        · simp [hdi] at hi
        · rw [if_neg hdi] at hi
          exact ⟨i, hdi, hi⟩
      · rintro ⟨i, hdi, hpi⟩
        exact ⟨i, Finset.mem_univ i, by rwa [if_neg hdi]⟩
    have hS_iff : S ≠ ∞ ↔ ∀ i : I, d i ≠ 0 → p i ≠ 0 → k ≤ capacity p (takeOne d i) := by
      rw [finset_sum_ne_top_iff]
      constructor
      · intro h i hdi hpi
        have hi := h i (Finset.mem_univ i)
        rw [if_neg hdi, ne_eq, ENNReal.mul_eq_top] at hi
        have hv : value p k (takeOne d i) ≠ ∞ := by
          intro htop
          exact hi (Or.inl ⟨hpi, htop⟩)
        exact (ih (takeOne d i)).mp hv
      · intro h i _
        by_cases hdi : d i = 0
        · simp [hdi]
        · rw [if_neg hdi]
          by_cases hpi : p i = 0
          · simp [hpi]
          · rw [ne_eq, ENNReal.mul_eq_top]
            rintro (⟨_, htop⟩ | ⟨htop, _⟩)
            · exact ((ih (takeOne d i)).mpr (h i hdi hpi)) htop
            · exact hp_ne_top i htop
    rw [hA_iff, hS_iff]
    constructor
    · rintro ⟨⟨i₀, hdi₀, hpi₀⟩, hS⟩
      have hcap := capacity_takeOne p d i₀ hdi₀ hpi₀
      have hk := hS i₀ hdi₀ hpi₀
      omega
    · intro hle
      constructor
      · by_contra hno
        push Not at hno
        have hcap0 : capacity p d = 0 := by
          unfold capacity
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hdi : d i = 0
          · simp [hdi]
          · simp [hno i hdi]
        omega
      · intro i hdi hpi
        have hcap := capacity_takeOne p d i hdi hpi
        omega

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L p d N hsum _ _ _
  have heq := drawMean_eq_value p N d
  refine ⟨heq, ?_⟩
  rw [heq]
  exact value_ne_top_iff p hsum N d

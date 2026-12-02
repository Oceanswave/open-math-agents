import OMAStatements.S_arxiv_2501_15978

-- Credit: @Oceanswave

/-!
Each involution `τ` of `Fin n` decomposes into `τ.cycleType.card` disjoint transpositions and
`numFixed τ = n - 2 * τ.cycleType.card` fixed points, so `n - numFixed τ = 2 * τ.cycleType.card`
and `Equiv.Perm.sign τ = (-1) ^ τ.cycleType.card`. For any permutation `σ` of `Fin n`, each
even-length cycle contributes `-1` to `Equiv.Perm.sign σ` while each odd-length cycle (including
fixed points) contributes `1`, so `Equiv.Perm.sign σ = (-1) ^ ∑ i ∈ Icc 1 n, σ.partition.parts.count (2 * i)`.
Comparing the signs of `τR * τG * τB` and `τR`, `τG`, `τB` equates the two exponents modulo `2`,
and multiplying by `2` gives `3n - k ≡ 2 ∑ μ_{2i} [ZMOD 4]`.
-/

open OMA.S_arxiv_2501_15978

private lemma neg_one_units_sq : (-1 : ℤˣ) ^ 2 = 1 :=
  Units.ext (by simp only [Units.val_pow_eq_pow_val, Units.coe_neg_one, Units.val_one]; norm_num)

private lemma involution_cycleType {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ * τ = 1) :
    τ.cycleType = Multiset.replicate τ.cycleType.card 2 := by
  have h2 : τ ^ 2 = 1 := by rw [sq, hτ]
  exact Equiv.Perm.cycleType_of_pow_prime_eq_one h2

private lemma involution_sign {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ * τ = 1) :
    Equiv.Perm.sign τ = (-1 : ℤˣ) ^ τ.cycleType.card := by
  rw [Equiv.Perm.sign_of_cycleType']
  conv_lhs => rw [involution_cycleType hτ]
  rw [Multiset.map_replicate, Multiset.prod_replicate]
  congr 1

private lemma involution_sub_numFixed {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ * τ = 1) :
    (n : ℤ) - (numFixed τ : ℤ) = 2 * (τ.cycleType.card : ℤ) := by
  have hfilt : (Finset.univ.filter fun j : Fin n => τ j = j) = τ.supportᶜ := by
    ext j
    simp [Equiv.Perm.mem_support]
  have hfix : numFixed τ = n - τ.cycleType.sum := by
    rw [numFixed, hfilt, Finset.card_compl, Fintype.card_fin, Equiv.Perm.sum_cycleType]
  have hsum : τ.cycleType.sum = 2 * τ.cycleType.card := by
    conv_lhs => rw [involution_cycleType hτ]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hle : τ.cycleType.sum ≤ n := by
    simpa [Fintype.card_fin] using τ.sum_cycleType_le
  omega

private lemma multiset_sign_eq_pow_count_even (n : ℕ) :
    ∀ s : Multiset ℕ, (∀ c ∈ s, 1 ≤ c ∧ c ≤ n) →
      (s.map fun c => -(-1 : ℤˣ) ^ c).prod =
        (-1 : ℤˣ) ^ (∑ i ∈ Finset.Icc 1 n, s.count (2 * i)) := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp
  | cons a t ih =>
    intro h
    have ha : 1 ≤ a ∧ a ≤ n := h a (Multiset.mem_cons_self a t)
    have ht : ∀ c ∈ t, 1 ≤ c ∧ c ≤ n := fun c hc => h c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.map_cons, Multiset.prod_cons, ih ht]
    rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
    · have ha2 : a = 2 * r := by omega
      have hr_mem : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
      have hsign : -(-1 : ℤˣ) ^ a = -1 := by
        rw [ha2, pow_mul, neg_one_units_sq, one_pow]
      have hsum : (∑ i ∈ Finset.Icc 1 n, (a ::ₘ t).count (2 * i)) =
          (∑ i ∈ Finset.Icc 1 n, t.count (2 * i)) + 1 := by
        have hterm : ∀ i ∈ Finset.Icc 1 n,
            (a ::ₘ t).count (2 * i) = t.count (2 * i) + if i = r then 1 else 0 := by
          intro i _
          by_cases hir : i = r
          · subst hir
            rw [ha2, Multiset.count_cons_self, if_pos rfl]
          · have hne : 2 * i ≠ a := by omega
            rw [Multiset.count_cons_of_ne hne, if_neg hir, add_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
          Finset.sum_ite_eq_of_mem' (Finset.Icc 1 n) r (fun _ => 1) hr_mem]
      rw [hsign, hsum, pow_add, pow_one, mul_comm]
    · have hsign : -(-1 : ℤˣ) ^ a = 1 := by
        rw [hr, pow_add, pow_mul, neg_one_units_sq, one_pow, one_mul, pow_one, neg_neg]
      have hsum : (∑ i ∈ Finset.Icc 1 n, (a ::ₘ t).count (2 * i)) =
          ∑ i ∈ Finset.Icc 1 n, t.count (2 * i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : 2 * i ≠ a := by omega
        rw [Multiset.count_cons_of_ne hne]
      rw [hsign, one_mul, hsum]

private lemma perm_sign_eq_pow_mu {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (∑ i ∈ Finset.Icc 1 n, σ.partition.parts.count (2 * i)) := by
  have hparts : (σ.partition.parts.map fun c => -(-1 : ℤˣ) ^ c).prod =
      (σ.cycleType.map fun c => -(-1 : ℤˣ) ^ c).prod := by
    rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, pow_one, neg_neg, one_pow, mul_one]
  rw [Equiv.Perm.sign_of_cycleType', ← hparts]
  refine multiset_sign_eq_pow_count_even n σ.partition.parts fun c hc => ?_
  refine ⟨σ.partition.parts_pos hc, ?_⟩
  have hle : c ≤ σ.partition.parts.sum := Multiset.le_sum_of_mem hc
  rwa [σ.partition.parts_sum, Fintype.card_fin] at hle

private lemma mod_two_eq_of_neg_one_pow_eq {A B : ℕ}
    (h : (-1 : ℤˣ) ^ A = (-1 : ℤˣ) ^ B) : A % 2 = B % 2 := by
  have hpow (m : ℕ) : (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ (m % 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    rw [pow_add, pow_mul, neg_one_units_sq, one_pow, one_mul]
  rw [hpow A, hpow B] at h
  rcases Nat.mod_two_eq_zero_or_one A with hA | hA <;>
    rcases Nat.mod_two_eq_zero_or_one B with hB | hB
  · rw [hA, hB]
  · rw [hA, hB] at h
    have hz : (1 : ℤ) = -1 := by simpa using congrArg Units.val h
    norm_num at hz
  · rw [hA, hB] at h
    have hz : (-1 : ℤ) = 1 := by simpa using congrArg Units.val h
    norm_num at hz
  · rw [hA, hB]

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15978.main := by
  intro n τR τG τB hR hG hB _
  let A : ℕ := τR.cycleType.card + τG.cycleType.card + τB.cycleType.card
  let B : ℕ := ∑ i ∈ Finset.Icc 1 n, mu τR τG τB (2 * i)
  have hsign : (-1 : ℤˣ) ^ A = (-1 : ℤˣ) ^ B := by
    calc
      (-1 : ℤˣ) ^ A
        = (-1 : ℤˣ) ^ τR.cycleType.card * (-1 : ℤˣ) ^ τG.cycleType.card *
            (-1 : ℤˣ) ^ τB.cycleType.card := by simp only [A, pow_add]
      _ = Equiv.Perm.sign τR * Equiv.Perm.sign τG * Equiv.Perm.sign τB := by
          rw [involution_sign hR, involution_sign hG, involution_sign hB]
      _ = Equiv.Perm.sign (τR * τG * τB) := by simp only [map_mul]
      _ = (-1 : ℤˣ) ^ B := perm_sign_eq_pow_mu (τR * τG * τB)
  have hmod : A % 2 = B % 2 := mod_two_eq_of_neg_one_pow_eq hsign
  have hLHS : 3 * (n : ℤ) - (k τR τG τB : ℤ) = 2 * (A : ℤ) := by
    have h1 := involution_sub_numFixed hR
    have h2 := involution_sub_numFixed hG
    have h3 := involution_sub_numFixed hB
    simp only [k, A, Nat.cast_add]
    linarith
  have hRHS : 2 * ∑ i ∈ Finset.Icc 1 n, (mu τR τG τB (2 * i) : ℤ) = 2 * (B : ℤ) := by
    simp only [B, Nat.cast_sum]
  rw [hLHS, hRHS, Int.modEq_iff_dvd]
  exact ⟨((B / 2 : ℕ) : ℤ) - ((A / 2 : ℕ) : ℤ), by omega⟩

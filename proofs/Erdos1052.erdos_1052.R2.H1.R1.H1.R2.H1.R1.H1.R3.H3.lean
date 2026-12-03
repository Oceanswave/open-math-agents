import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3.H3`

Proves Subbarao–Warren's parity theorem (`1 ≤ n.factorization 2`) and seed odd-part divisibility
(`2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2`) for every unitary perfect number `n`,
from the multiplicative identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3.H3 := by
  intro n h
  obtain ⟨hpos, htot⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  have hn : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn).symm.trans htot
  have hn1 : 1 < n := by
    by_contra hle
    have heq : n = 1 := by omega
    subst heq
    simp at hprod
  have h2pos : 1 ≤ n.factorization 2 := by
    by_contra hlt
    have h2not : ¬ 2 ∣ n := fun h2d => by
      have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp h2d
      omega
    have h2mem : 2 ∉ n.primeFactors := fun hm => h2not (Nat.dvd_of_mem_primeFactors hm)
    have hpm : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn⟩
    by_cases hsing : n.primeFactors = {n.minFac}
    · have hneq : n = n.minFac ^ n.factorization n.minFac := by
        have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn
        rw [hsing, Finset.prod_singleton] at hself
        exact hself.symm
      rw [hsing, Finset.prod_singleton] at hprod
      omega
    · have hex : ∃ q ∈ n.primeFactors, q ≠ n.minFac := by
        by_contra hall
        apply hsing
        ext q
        simp only [Finset.mem_singleton]
        constructor
        · intro hq
          by_contra hqne
          exact hall ⟨q, hq, hqne⟩
        · rintro rfl
          exact hpm
      obtain ⟨q, hq, hqne⟩ := hex
      have heven_of : ∀ r ∈ n.primeFactors, 2 ∣ 1 + r ^ n.factorization r := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hr2 : r ≠ 2 := fun he => h2mem (he ▸ hr)
        obtain ⟨k, hk⟩ := (hrp.odd_of_ne_two hr2).pow (n := n.factorization r)
        exact ⟨k + 1, by omega⟩
      have hsub : ({n.minFac, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hpm
        · exact hq
      have hdvd_prod :
          (1 + n.minFac ^ n.factorization n.minFac) * (1 + q ^ n.factorization q) ∣ 2 * n := by
        have hpair :
            (∏ r ∈ ({n.minFac, q} : Finset ℕ), (1 + r ^ n.factorization r)) =
              (1 + n.minFac ^ n.factorization n.minFac) * (1 + q ^ n.factorization q) :=
          Finset.prod_pair (Ne.symm hqne)
        rw [← hprod, ← hpair]
        exact Finset.prod_dvd_prod_of_subset {n.minFac, q} n.primeFactors
          (fun r => 1 + r ^ n.factorization r) hsub
      have h4 : 2 * 2 ∣ 2 * n :=
        (mul_dvd_mul (heven_of _ hpm) (heven_of _ hq)).trans hdvd_prod
      obtain ⟨k, hk⟩ := h4
      exact h2not ⟨k, by omega⟩
  refine ⟨h2pos, ?_⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr h2pos, hn⟩
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hprod, show 2 ^ n.factorization 2 + 1 = 1 + 2 ^ n.factorization 2 by ring]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hsplit : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have hcancel : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    rw [pow_succ]
    calc 2 * n = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by rw [hcancel]
      _ = 2 ^ n.factorization 2 * 2 * (n / 2 ^ n.factorization 2) := by ring
  have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro h2sum
    obtain ⟨k, hk⟩ := h2pow
    obtain ⟨m, hm⟩ := h2sum
    omega
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
    hcop2.pow_right _
  rw [hsplit] at hdvd2n
  exact hcop.dvd_of_dvd_mul_left hdvd2n

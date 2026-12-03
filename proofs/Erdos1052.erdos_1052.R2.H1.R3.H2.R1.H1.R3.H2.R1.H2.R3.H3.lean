import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R3.H3`

Proves the simple odd-prime non-collision property for unitary perfect numbers: if `r` is an odd
prime with `n.factorization r ≤ 1`, then `r` cannot divide two distinct unitary factors
`1 + b ^ n.factorization b` and `1 + c ^ n.factorization c`, since otherwise `r ^ 2` divides
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`, forcing `r ^ 2 ∣ n` and
`2 ≤ n.factorization r`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3.H3 := by
  intro n r h hr hr2 hvr b hb c hc hbc hrb hrc
  obtain ⟨hpos, htot⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  have hn : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn).symm.trans htot
  have hsub : ({b, c} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hb
    · exact hc
  have hdvd_prod : (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) ∣ 2 * n := by
    have hpair :
        (∏ p ∈ ({b, c} : Finset ℕ), (1 + p ^ n.factorization p)) =
          (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) :=
      Finset.prod_pair hbc
    rw [← hprod, ← hpair]
    exact Finset.prod_dvd_prod_of_subset {b, c} n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
  have hr2_dvd : r ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hrb hrc).trans hdvd_prod
  have hcop : Nat.Coprime (r ^ 2) 2 := by
    refine (hr.coprime_iff_not_dvd.mpr ?_).pow_left 2
    intro hdvd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdvd)
  have hr2_n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2_dvd
  have h2le : 2 ≤ n.factorization r := (hr.pow_dvd_iff_le_factorization hn).mp hr2_n
  omega

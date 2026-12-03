import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R3.H1`

Establishes the multiplicative unitary-divisor sum identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` for every unitary perfect number `n`,
via the explicit bijection `S ↦ ∏ p ∈ S, p ^ n.factorization p` between subsets of
`n.primeFactors` and unitary divisors of `n` (following the powerset-bijection helper structure
from `@adammcarter`'s `Erdos1052.erdos_1052.R1`/`R2`, restated locally because the `R3` branch
cannot import `R2`).
-/

private def udiv (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d.Coprime (n / d))

private lemma mem_udiv {n d : ℕ} :
    d ∈ udiv n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [udiv, and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) : n ∈ udiv n := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (udiv n).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, udiv, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ} (h : d ∈ udiv n) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  by_cases hp : p ∈ d.primeFactors
  · rw [if_pos hp]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro hdiv
      have hgcd := Nat.dvd_gcd hpd hdiv
      rw [hc.gcd_eq_one] at hgcd
      exact hpp.not_dvd_one hgcd
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · rw [if_neg hp]
    by_contra hne
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  by_cases hq : q ∈ S
  · simp only [hq, ite_true, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS hq)
  · simp [hq]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ udiv n := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    by_cases hq : q ∈ S
    · simp [hq]
    · simp [hq]
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  by_cases hpS : p ∈ S
  · rw [if_pos hpS] at e2
    omega
  · rw [if_neg hpS] at e1
    omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ} (h : d ∈ udiv n) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, _⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3.H1 := by
  intro n ⟨hsum, hpos⟩
  have hn : n ≠ 0 := hpos.ne'
  have htot : ∑ d ∈ udiv n, d = 2 * n := by
    have hadd : ∑ d ∈ udiv n, d = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
      rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]
    rw [hadd, hsum]
    ring
  rw [← htot, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

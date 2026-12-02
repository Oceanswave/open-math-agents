import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Proof of `CongruentNumber.Tunnell_odd.R1.H2.R1.H3`: Fermat infinite descent ruling out
congruent numbers of the form `1`, `2`, primes `p ≡ 3 (mod 8)`, and `2p` for primes `p ≡ 5 (mod 8)`.
-/

namespace CongruentNumberDescentH3

private abbrev E (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

private lemma E_equation_iff (n : ℕ) (x y : ℚ) :
    (E n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [E, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linarith

private lemma E_negY (n : ℕ) (x y : ℚ) :
    (E n).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

private lemma two_nsmul_some_eq_zero_iff {n : ℕ} {x y : ℚ}
    {h : (E n).toAffine.Nonsingular x y} :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq, E_negY]
  exact ⟨fun ⟨_, hy⟩ => by linarith, fun hy => ⟨rfl, by linarith⟩⟩

/- ### Elementary `ℕ` arithmetic, Pythagorean triples, and coprime squares -/

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · left
    have hsq : n ^ 2 = 4 * (n / 2) ^ 2 := by
      have : n = 2 * (n / 2) := by omega
      conv_lhs => rw [this]
      ring
    omega
  · right
    have hsq : n ^ 2 = 4 * ((n / 2) ^ 2 + n / 2) + 1 := by
      have : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega

private lemma odd_sq_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (n / 2) with h0 | h1
  · have hn4 : n = 4 * ((n / 2) / 2) + 1 := by omega
    have hsq : n ^ 2 = 8 * (2 * ((n / 2) / 2) ^ 2 + (n / 2) / 2) + 1 := by
      conv_lhs => rw [hn4]
      ring
    omega
  · have hn4 : n = 4 * ((n / 2) / 2) + 3 := by omega
    have hsq : n ^ 2 = 8 * (2 * ((n / 2) / 2) ^ 2 + 3 * ((n / 2) / 2) + 1) + 1 := by
      conv_lhs => rw [hn4]
      ring
    omega

private lemma sq_odd_iff {n : ℕ} : n ^ 2 % 2 = 1 ↔ n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨k, rfl⟩
    have hsq : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    omega
  · have hsq : n ^ 2 % 8 = 1 := odd_sq_mod_eight h1
    omega

private lemma sub_mul_add_eq {m n : ℕ} (h : n ≤ m) :
    (m - n) * (m + n) = m ^ 2 - n ^ 2 := by
  have hmn : m - n + n = m := Nat.sub_add_cancel h
  have h1 : (m - n) * (m + n) + n ^ 2 = m ^ 2 := by
    calc (m - n) * (m + n) + n ^ 2
        = (m - n) * ((m - n + n) + n) + n ^ 2 := by rw [hmn]
      _ = (m - n + n) ^ 2 := by ring
      _ = m ^ 2 := by rw [hmn]
  omega

private lemma ppt_parity {A B C : ℕ} (hcop : Nat.Coprime A B) (hpyth : A ^ 2 + B ^ 2 = C ^ 2) :
    (A % 2 = 0 ∧ B % 2 = 1) ∨ (A % 2 = 1 ∧ B % 2 = 0) := by
  by_cases hA : A % 2 = 0
  · by_cases hB : B % 2 = 0
    · exfalso
      have hd : 2 ∣ Nat.gcd A B :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hA) (Nat.dvd_of_mod_eq_zero hB)
      rw [hcop.gcd_eq_one] at hd
      have := Nat.le_of_dvd Nat.one_pos hd
      omega
    · exact Or.inl ⟨hA, by omega⟩
  · by_cases hB : B % 2 = 0
    · exact Or.inr ⟨by omega, hB⟩
    · exfalso
      have hA8 : A ^ 2 % 8 = 1 := odd_sq_mod_eight (by omega)
      have hB8 : B ^ 2 % 8 = 1 := odd_sq_mod_eight (by omega)
      have hC4 := sq_mod_four C
      omega

private lemma coprime_mul_eq_sq {a b c : ℕ} (hab : Nat.Coprime a b) (h : a * b = c ^ 2) :
    (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) := by
  have hu : IsUnit (gcd a b) := by
    rw [gcd_eq_nat_gcd, hab.gcd_eq_one]
    exact isUnit_one
  have hu' : IsUnit (gcd b a) := by
    rw [gcd_eq_nat_gcd, hab.symm.gcd_eq_one]
    exact isUnit_one
  exact ⟨exists_eq_pow_of_mul_eq_pow hu h,
    exists_eq_pow_of_mul_eq_pow hu' (by rw [mul_comm]; exact h)⟩

private lemma coprime_mul_eq_prime_mul_sq {a b c p : ℕ} (hp : p.Prime)
    (hab : Nat.Coprime a b) (h : a * b = p * c ^ 2) :
    (∃ u v : ℕ, a = p * u ^ 2 ∧ b = v ^ 2) ∨ (∃ u v : ℕ, a = u ^ 2 ∧ b = p * v ^ 2) := by
  have hdvd : p ∣ a * b := ⟨c ^ 2, h⟩
  rcases hp.dvd_mul.mp hdvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
  · left
    have hmul : p * (a' * b) = p * c ^ 2 := by rw [← mul_assoc, ← ha', h]
    have hsq : a' * b = c ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hcop' : Nat.Coprime a' b := hab.coprime_dvd_left ⟨p, by rw [ha', mul_comm]⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq hcop' hsq
    exact ⟨u, v, by rw [ha', hu], hv⟩
  · right
    have hmul : p * (a * b') = p * c ^ 2 := by
      calc p * (a * b') = a * (p * b') := by ring
        _ = a * b := by rw [← hb']
        _ = p * c ^ 2 := h
    have hsq : a * b' = c ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hcop' : Nat.Coprime a b' := hab.coprime_dvd_right ⟨p, by rw [hb', mul_comm]⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq hcop' hsq
    exact ⟨u, v, hu, by rw [hb', hv]⟩

private lemma coprime4_mul_eq_sq {a b c d v : ℕ}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (had : Nat.Coprime a d)
    (hbc : Nat.Coprime b c) (hbd : Nat.Coprime b d) (hcd : Nat.Coprime c d)
    (h : a * b * c * d = v ^ 2) :
    ∃ x y z w : ℕ, a = x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2 := by
  have ha : Nat.Coprime a (b * c * d) := (hab.mul_right hac).mul_right had
  have h1 : a * (b * c * d) = v ^ 2 := by rw [← h]; ring
  obtain ⟨⟨x, hx⟩, ⟨t, ht⟩⟩ := coprime_mul_eq_sq ha h1
  have hb : Nat.Coprime b (c * d) := hbc.mul_right hbd
  have h2 : b * (c * d) = t ^ 2 := by rw [← ht]; ring
  obtain ⟨⟨y, hy⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hb h2
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := coprime_mul_eq_sq hcd hs
  exact ⟨x, y, z, w, hx, hy, hz, hw⟩

private lemma coprime4_mul_eq_prime_mul_sq {a b c d v p : ℕ} (hp : p.Prime)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (had : Nat.Coprime a d)
    (hbc : Nat.Coprime b c) (hbd : Nat.Coprime b d) (hcd : Nat.Coprime c d)
    (h : a * b * c * d = p * v ^ 2) :
    (∃ x y z w : ℕ, a = p * x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
      (∃ x y z w : ℕ, a = x ^ 2 ∧ b = p * y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
      (∃ x y z w : ℕ, a = x ^ 2 ∧ b = y ^ 2 ∧ c = p * z ^ 2 ∧ d = w ^ 2) ∨
      (∃ x y z w : ℕ, a = x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = p * w ^ 2) := by
  have hdvd : p ∣ a * b * c * d := ⟨v ^ 2, h⟩
  rcases hp.dvd_mul.mp hdvd with h1 | ⟨d', hd'⟩
  · rcases hp.dvd_mul.mp h1 with h2 | ⟨c', hc'⟩
    · rcases hp.dvd_mul.mp h2 with ⟨a', ha'⟩ | ⟨b', hb'⟩
      · left
        have hmul : p * (a' * b * c * d) = p * v ^ 2 := by
          calc p * (a' * b * c * d) = (p * a') * b * c * d := by ring
            _ = a * b * c * d := by rw [← ha']
            _ = p * v ^ 2 := h
        have hsq := Nat.eq_of_mul_eq_mul_left hp.pos hmul
        have hda : a' ∣ a := ⟨p, by rw [ha', mul_comm]⟩
        obtain ⟨x, y, z, w, hx, hy, hz, hw⟩ := coprime4_mul_eq_sq
          (hab.coprime_dvd_left hda) (hac.coprime_dvd_left hda) (had.coprime_dvd_left hda)
          hbc hbd hcd hsq
        exact ⟨x, y, z, w, by rw [ha', hx], hy, hz, hw⟩
      · right; left
        have hmul : p * (a * b' * c * d) = p * v ^ 2 := by
          calc p * (a * b' * c * d) = a * (p * b') * c * d := by ring
            _ = a * b * c * d := by rw [← hb']
            _ = p * v ^ 2 := h
        have hsq := Nat.eq_of_mul_eq_mul_left hp.pos hmul
        have hdb : b' ∣ b := ⟨p, by rw [hb', mul_comm]⟩
        obtain ⟨x, y, z, w, hx, hy, hz, hw⟩ := coprime4_mul_eq_sq
          (hab.coprime_dvd_right hdb) hac had
          (hbc.coprime_dvd_left hdb) (hbd.coprime_dvd_left hdb) hcd hsq
        exact ⟨x, y, z, w, hx, by rw [hb', hy], hz, hw⟩
    · right; right; left
      have hmul : p * (a * b * c' * d) = p * v ^ 2 := by
        calc p * (a * b * c' * d) = a * b * (p * c') * d := by ring
          _ = a * b * c * d := by rw [← hc']
          _ = p * v ^ 2 := h
      have hsq := Nat.eq_of_mul_eq_mul_left hp.pos hmul
      have hdc : c' ∣ c := ⟨p, by rw [hc', mul_comm]⟩
      obtain ⟨x, y, z, w, hx, hy, hz, hw⟩ := coprime4_mul_eq_sq
        hab (hac.coprime_dvd_right hdc) had
        (hbc.coprime_dvd_right hdc) hbd (hcd.coprime_dvd_left hdc) hsq
      exact ⟨x, y, z, w, hx, hy, by rw [hc', hz], hw⟩
  · right; right; right
    have hmul : p * (a * b * c * d') = p * v ^ 2 := by
      calc p * (a * b * c * d') = a * b * c * (p * d') := by ring
        _ = a * b * c * d := by rw [← hd']
        _ = p * v ^ 2 := h
    have hsq := Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hdd : d' ∣ d := ⟨p, by rw [hd', mul_comm]⟩
    obtain ⟨x, y, z, w, hx, hy, hz, hw⟩ := coprime4_mul_eq_sq
      hab hac (had.coprime_dvd_right hdd)
      hbc (hbd.coprime_dvd_right hdd) (hcd.coprime_dvd_right hdd) hsq
    exact ⟨x, y, z, w, hx, hy, hz, by rw [hd', hw]⟩

private lemma ppt_param {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcop : Nat.Coprime A B) (hA2 : A % 2 = 0) (hB2 : B % 2 = 1)
    (hpyth : A ^ 2 + B ^ 2 = C ^ 2) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      A = 2 * m * n ∧ B = m ^ 2 - n ^ 2 ∧ C = m ^ 2 + n ^ 2 := by
  have hBC : B < C := by
    by_contra h
    have : C ≤ B := by omega
    nlinarith
  have hC2 : C % 2 = 1 := by
    have hA4 : A ^ 2 % 2 = 0 := by
      rcases Nat.dvd_of_mod_eq_zero hA2 with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    have hB4 : B ^ 2 % 2 = 1 := sq_odd_iff.mpr hB2
    exact sq_odd_iff.mp (by omega)
  set u := (C - B) / 2
  set v := (C + B) / 2
  set a := A / 2
  have hu_def : u = (C - B) / 2 := rfl
  have hv_def : v = (C + B) / 2 := rfl
  have ha_def : a = A / 2 := rfl
  have hu2 : 2 * u = C - B := by omega
  have hv2 : 2 * v = C + B := by omega
  have ha2 : 2 * a = A := by omega
  have hCuv : u + v = C := by omega
  have hBuv : B + u = v := by omega
  have huv_sq : u * v = a ^ 2 := by
    have h1 : B ^ 2 + 4 * (u * v) = C ^ 2 := by
      have hBC' : B + 2 * u = C := by omega
      calc B ^ 2 + 4 * (u * v) = B ^ 2 + 4 * u * (B + u) := by rw [hBuv]; ring
        _ = (B + 2 * u) ^ 2 := by ring
        _ = C ^ 2 := by rw [hBC']
    have h2 : A ^ 2 = 4 * a ^ 2 := by rw [← ha2]; ring
    omega
  have hcop_uv : Nat.Coprime u v := by
    apply Nat.coprime_of_dvd
    intro q hq hqu hqv
    have hqB : q ∣ B := (Nat.dvd_add_left hqu).mp (by rwa [hBuv])
    have hqA2 : q ∣ A ^ 2 := by
      have hA4 : A ^ 2 = 4 * u * v := by
        calc A ^ 2 = 4 * a ^ 2 := by rw [← ha2]; ring
          _ = 4 * (u * v) := by rw [← huv_sq]
          _ = 4 * u * v := by ring
      rw [hA4]
      exact dvd_mul_of_dvd_right hqv (4 * u)
    have hqA : q ∣ A := hq.dvd_of_dvd_pow hqA2
    have hq1 : q ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqA hqB
    exact hq.not_dvd_one hq1
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := coprime_mul_eq_sq hcop_uv huv_sq
  have hCeq : C = m ^ 2 + n ^ 2 := by omega
  have hBeq : B = m ^ 2 - n ^ 2 := by omega
  have hAeq : A = 2 * m * n := by
    have hsq : A ^ 2 = (2 * m * n) ^ 2 := by
      calc A ^ 2 = 4 * a ^ 2 := by rw [← ha2]; ring
        _ = 4 * (u * v) := by rw [← huv_sq]
        _ = 4 * (n ^ 2 * m ^ 2) := by rw [hn, hm]
        _ = (2 * m * n) ^ 2 := by ring
    exact Nat.pow_left_injective two_ne_zero hsq
  have hn0 : 0 < n := by
    by_contra h0
    have hn' : n = 0 := by omega
    rw [hn', mul_zero] at hAeq
    omega
  have hnm : n < m := by
    have hnm2 : n ^ 2 < m ^ 2 := by omega
    by_contra h
    have : m ≤ n := by omega
    nlinarith
  have hcop_mn : Nat.Coprime m n := by
    have h1 : Nat.Coprime (m ^ 2) (n ^ 2) := by rw [← hm, ← hn]; exact hcop_uv.symm
    exact (h1.coprime_dvd_left (dvd_pow_self m two_ne_zero)).coprime_dvd_right
      (dvd_pow_self n two_ne_zero)
  have hpar : m % 2 ≠ n % 2 := by
    intro heq
    have hm2 : m ^ 2 % 2 = n ^ 2 % 2 := by
      by_cases h : n % 2 = 1
      · rw [sq_odd_iff.mpr (heq.trans h), sq_odd_iff.mpr h]
      · have h1 : ¬ m ^ 2 % 2 = 1 := fun hc => by have := sq_odd_iff.mp hc; omega
        have h2 : ¬ n ^ 2 % 2 = 1 := fun hc => by have := sq_odd_iff.mp hc; omega
        omega
    have hadd : B + n ^ 2 = m ^ 2 := by omega
    omega
  exact ⟨m, n, hn0, hnm, hcop_mn, hpar, hAeq, hBeq, hCeq⟩

private lemma four_factors_coprime {m n : ℕ} (hnm : n < m) (hcop : Nat.Coprime m n)
    (hpar : m % 2 ≠ n % 2) :
    Nat.Coprime m (m - n) ∧ Nat.Coprime m (m + n) ∧
      Nat.Coprime n (m - n) ∧ Nat.Coprime n (m + n) ∧
      Nat.Coprime (m - n) (m + n) ∧ (m - n) % 2 = 1 ∧ (m + n) % 2 = 1 := by
  have hsub_odd : (m - n) % 2 = 1 := by omega
  have hadd_odd : (m + n) % 2 = 1 := by omega
  have hm_sub : Nat.Coprime m (m - n) := by
    apply Nat.coprime_of_dvd
    intro q hq hqm hqsub
    have hqn : q ∣ n := (Nat.dvd_add_right hqsub).mp (by rwa [Nat.sub_add_cancel hnm.le])
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqm hqn)
  have hm_add : Nat.Coprime m (m + n) := by
    apply Nat.coprime_of_dvd
    intro q hq hqm hqadd
    have hqn : q ∣ n := (Nat.dvd_add_right hqm).mp hqadd
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqm hqn)
  have hn_sub : Nat.Coprime n (m - n) := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hqsub
    have hqm : q ∣ m := by rw [← Nat.sub_add_cancel hnm.le]; exact dvd_add hqsub hqn
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqm hqn)
  have hn_add : Nat.Coprime n (m + n) := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hqadd
    have hqm : q ∣ m := (Nat.dvd_add_left hqn).mp hqadd
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqm hqn)
  have hsub_add : Nat.Coprime (m - n) (m + n) := by
    apply Nat.coprime_of_dvd
    intro q hq hqsub hqadd
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqsub
      rcases hqsub with ⟨k, hk⟩
      omega
    have hq2m : q ∣ 2 * m := by
      have : (m - n) + (m + n) = 2 * m := by omega
      rw [← this]; exact dvd_add hqsub hqadd
    have hq2n : q ∣ 2 * n := by
      have : (m - n) + 2 * n = m + n := by omega
      exact (Nat.dvd_add_right hqsub).mp (by rwa [this])
    have hqm : q ∣ m := (hq.dvd_mul.mp hq2m).resolve_left
      (fun h => hq2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h) hq.two_le))
    have hqn : q ∣ n := (hq.dvd_mul.mp hq2n).resolve_left
      (fun h => hq2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h) hq.two_le))
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqm hqn)
  exact ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add, hsub_odd, hadd_odd⟩

private lemma half_sum_diff_step {m n c e : ℕ} (hn : 0 < n) (hnm : n < m)
    (hcop : Nat.Coprime m n) (hsub : m - n = c ^ 2) (hadd : m + n = e ^ 2)
    (hsub_odd : (m - n) % 2 = 1) (hadd_odd : (m + n) % 2 = 1) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ Nat.Coprime M N ∧ M ^ 2 + N ^ 2 = m ∧ 2 * M * N = n := by
  have hc_odd : c % 2 = 1 := sq_odd_iff.mp (by rw [← hsub]; exact hsub_odd)
  have he_odd : e % 2 = 1 := sq_odd_iff.mp (by rw [← hadd]; exact hadd_odd)
  have hce2 : c ^ 2 < e ^ 2 := by omega
  have hce : c < e := by
    by_contra h
    have : e ≤ c := by omega
    nlinarith
  set M := (e + c) / 2
  set N := (e - c) / 2
  have hM_def : M = (e + c) / 2 := rfl
  have hN_def : N = (e - c) / 2 := rfl
  have hMN_e : M + N = e := by omega
  have hNc_M : N + c = M := by omega
  have hM0 : 0 < M := by omega
  have hN0 : 0 < N := by omega
  have hsum : M ^ 2 + N ^ 2 = m := by
    have h1 : e ^ 2 + c ^ 2 = 2 * (M ^ 2 + N ^ 2) := by
      have : e = 2 * N + c := by omega
      have hM' : M = N + c := by omega
      rw [this, hM']; ring
    omega
  have hprod : 2 * M * N = n := by
    have h1 : e ^ 2 = c ^ 2 + 2 * (2 * M * N) := by
      have : e = 2 * N + c := by omega
      have hM' : M = N + c := by omega
      rw [this, hM']; ring
    omega
  have hcop_MN : Nat.Coprime M N := by
    apply Nat.coprime_of_dvd
    intro q hq hqM hqN
    have hqe : q ∣ e := by rw [← hMN_e]; exact dvd_add hqM hqN
    have hqc : q ∣ c := (Nat.dvd_add_right hqN).mp (by rwa [hNc_M])
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqe
      rcases hqe with ⟨k, hk⟩
      omega
    have hqsub : q ∣ m - n := by rw [hsub]; exact dvd_trans hqc (dvd_pow_self c two_ne_zero)
    have hqadd : q ∣ m + n := by rw [hadd]; exact dvd_trans hqe (dvd_pow_self e two_ne_zero)
    have hq2m : q ∣ 2 * m := by
      have : (m - n) + (m + n) = 2 * m := by omega
      rw [← this]; exact dvd_add hqsub hqadd
    have hq2n : q ∣ 2 * n := by
      have : (m - n) + 2 * n = m + n := by omega
      exact (Nat.dvd_add_right hqsub).mp (by rwa [this])
    have hqm : q ∣ m := (hq.dvd_mul.mp hq2m).resolve_left
      (fun h => hq2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h) hq.two_le))
    have hqn : q ∣ n := (hq.dvd_mul.mp hq2n).resolve_left
      (fun h => hq2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h) hq.two_le))
    exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqm hqn)
  exact ⟨M, N, hM0, hN0, hcop_MN, hsum, hprod⟩

/- ### Reduction from `E_d(ℚ)` to a primitive Pythagorean triple with `A * B = 2 * d * v ^ 2` -/

private lemma curve_to_rat_triangle {d : ℕ} (hd : 0 < d) {x y : ℚ} (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (d : ℚ) := by
  set a₀ : ℚ := (x ^ 2 - (d : ℚ) ^ 2) / y
  set b₀ : ℚ := 2 * (d : ℚ) * x / y
  set c₀ : ℚ := (x ^ 2 + (d : ℚ) ^ 2) / y
  have hpyth₀ : a₀ ^ 2 + b₀ ^ 2 = c₀ ^ 2 := by
    dsimp only [a₀, b₀, c₀]
    rw [div_pow, div_pow, div_pow, ← add_div]
    congr 1
    ring
  have hab₀ : a₀ * b₀ = 2 * (d : ℚ) := by
    dsimp only [a₀, b₀]
    rw [div_mul_div_comm, ← sq]
    have hnum : (x ^ 2 - (d : ℚ) ^ 2) * (2 * (d : ℚ) * x) = 2 * (d : ℚ) * y ^ 2 := by
      rw [heq]; ring
    rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)]
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have ha₀ : a₀ ≠ 0 := fun h => by rw [h, zero_mul] at hab₀; linarith
  have hb₀ : b₀ ≠ 0 := fun h => by rw [h, mul_zero] at hab₀; linarith
  have hc₀ : c₀ ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hpyth₀
    have ha2 : 0 < a₀ ^ 2 := sq_pos_of_ne_zero ha₀
    linarith [sq_nonneg b₀]
  refine ⟨|a₀|, |b₀|, |c₀|, abs_pos.mpr ha₀, abs_pos.mpr hb₀, abs_pos.mpr hc₀, ?_, ?_⟩
  · rw [sq_abs, sq_abs, sq_abs]; exact hpyth₀
  · rw [← abs_mul, hab₀, abs_of_pos (by linarith)]

private lemma rat_triangle_to_ppt {d : ℕ} (hsqf : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ d)
    {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hab : a * b = 2 * (d : ℚ)) :
    ∃ A B C v : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < v ∧
      Nat.Coprime A B ∧ A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B = 2 * d * v ^ 2 := by
  have han : 0 < a.num := Rat.num_pos.mpr ha
  have hbn : 0 < b.num := Rat.num_pos.mpr hb
  have hcn : 0 < c.num := Rat.num_pos.mpr hc
  have hK0 : 0 < a.den * b.den * c.den := Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos
  set K : ℕ := a.den * b.den * c.den
  set A₀ : ℕ := a.num.natAbs * b.den * c.den
  set B₀ : ℕ := b.num.natAbs * a.den * c.den
  set C₀ : ℕ := c.num.natAbs * a.den * b.den
  have hA₀q : (A₀ : ℚ) = a * (K : ℚ) := by
    have hnum : (a.num.natAbs : ℚ) = (a.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg han.le]
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    calc (A₀ : ℚ) = (a.num : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by
          dsimp only [A₀]; push_cast; rw [hnum]
      _ = ((a.num : ℚ) / (a.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
          have : ((a.num : ℚ) / (a.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) =
              ((a.num : ℚ) / (a.den : ℚ) * (a.den : ℚ)) * (b.den : ℚ) * (c.den : ℚ) := by ring
          rw [this, div_mul_cancel₀ _ hden]
      _ = a * (K : ℚ) := by dsimp only [K]; push_cast; rw [a.num_div_den]
  have hB₀q : (B₀ : ℚ) = b * (K : ℚ) := by
    have hnum : (b.num.natAbs : ℚ) = (b.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hbn.le]
    have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
    calc (B₀ : ℚ) = (b.num : ℚ) * (a.den : ℚ) * (c.den : ℚ) := by
          dsimp only [B₀]; push_cast; rw [hnum]
      _ = ((b.num : ℚ) / (b.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
          have : ((b.num : ℚ) / (b.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) =
              ((b.num : ℚ) / (b.den : ℚ) * (b.den : ℚ)) * (a.den : ℚ) * (c.den : ℚ) := by ring
          rw [this, div_mul_cancel₀ _ hden]
      _ = b * (K : ℚ) := by dsimp only [K]; push_cast; rw [b.num_div_den]
  have hC₀q : (C₀ : ℚ) = c * (K : ℚ) := by
    have hnum : (c.num.natAbs : ℚ) = (c.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hcn.le]
    have hden : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
    calc (C₀ : ℚ) = (c.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
          dsimp only [C₀]; push_cast; rw [hnum]
      _ = ((c.num : ℚ) / (c.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
          have : ((c.num : ℚ) / (c.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) =
              ((c.num : ℚ) / (c.den : ℚ) * (c.den : ℚ)) * (a.den : ℚ) * (b.den : ℚ) := by ring
          rw [this, div_mul_cancel₀ _ hden]
      _ = c * (K : ℚ) := by dsimp only [K]; push_cast; rw [c.num_div_den]
  have hpyth₀ : A₀ ^ 2 + B₀ ^ 2 = C₀ ^ 2 := by
    have hq : ((A₀ ^ 2 + B₀ ^ 2 : ℕ) : ℚ) = ((C₀ ^ 2 : ℕ) : ℚ) := by
      push_cast
      rw [hA₀q, hB₀q, hC₀q]
      calc (a * K) ^ 2 + (b * K) ^ 2 = (a ^ 2 + b ^ 2) * (K : ℚ) ^ 2 := by ring
        _ = c ^ 2 * (K : ℚ) ^ 2 := by rw [hpyth]
        _ = (c * K) ^ 2 := by ring
    exact_mod_cast hq
  have hab₀ : A₀ * B₀ = 2 * d * K ^ 2 := by
    have hq : ((A₀ * B₀ : ℕ) : ℚ) = ((2 * d * K ^ 2 : ℕ) : ℚ) := by
      push_cast
      rw [hA₀q, hB₀q]
      calc (a * K) * (b * K) = (a * b) * (K : ℚ) ^ 2 := by ring
        _ = 2 * (d : ℚ) * (K : ℚ) ^ 2 := by rw [hab]
    exact_mod_cast hq
  have hA₀_pos : 0 < A₀ := by
    have hq : (0 : ℚ) < (A₀ : ℚ) := by rw [hA₀q]; exact mul_pos ha (Nat.cast_pos.mpr hK0)
    exact_mod_cast hq
  have hB₀_pos : 0 < B₀ := by
    have hq : (0 : ℚ) < (B₀ : ℚ) := by rw [hB₀q]; exact mul_pos hb (Nat.cast_pos.mpr hK0)
    exact_mod_cast hq
  have hC₀_pos : 0 < C₀ := by
    have hq : (0 : ℚ) < (C₀ : ℚ) := by rw [hC₀q]; exact mul_pos hc (Nat.cast_pos.mpr hK0)
    exact_mod_cast hq
  obtain ⟨g, A, B, hg, hcopAB, hA₀, hB₀⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left B₀ hA₀_pos)
  have hgC : g ∣ C₀ := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    refine ⟨A ^ 2 + B ^ 2, ?_⟩
    rw [← hpyth₀, hA₀, hB₀]; ring
  rcases hgC with ⟨C, hC₀⟩
  have hpythAB : A ^ 2 + B ^ 2 = C ^ 2 := by
    have hmul : g ^ 2 * (A ^ 2 + B ^ 2) = g ^ 2 * C ^ 2 := by
      calc g ^ 2 * (A ^ 2 + B ^ 2) = (A * g) ^ 2 + (B * g) ^ 2 := by ring
        _ = A₀ ^ 2 + B₀ ^ 2 := by rw [← hA₀, ← hB₀]
        _ = C₀ ^ 2 := hpyth₀
        _ = (g * C) ^ 2 := by rw [hC₀]
        _ = g ^ 2 * C ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg 2) hmul
  have hA_pos : 0 < A := by
    by_contra h0; have : A = 0 := by omega
    rw [this, zero_mul] at hA₀; omega
  have hB_pos : 0 < B := by
    by_contra h0; have : B = 0 := by omega
    rw [this, zero_mul] at hB₀; omega
  have hC_pos : 0 < C := by
    by_contra h0; have : C = 0 := by omega
    rw [this, mul_zero] at hC₀; omega
  obtain ⟨h, u, v, hh, hcop_uv, hg_eq, hK_eq⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left K hg)
  have huv_eq : u ^ 2 * (A * B) = 2 * d * v ^ 2 := by
    have hmul : h ^ 2 * (u ^ 2 * (A * B)) = h ^ 2 * (2 * d * v ^ 2) := by
      calc h ^ 2 * (u ^ 2 * (A * B)) = (A * (u * h)) * (B * (u * h)) := by ring
        _ = A₀ * B₀ := by rw [← hg_eq, ← hA₀, ← hB₀]
        _ = 2 * d * K ^ 2 := hab₀
        _ = 2 * d * (v * h) ^ 2 := by rw [hK_eq]
        _ = h ^ 2 * (2 * d * v ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hh 2) hmul
  have hv_pos : 0 < v := by
    by_contra h0; have : v = 0 := by omega
    rw [this, zero_mul] at hK_eq; omega
  have hu1 : u = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hne
    have hq2u : q ^ 2 ∣ u ^ 2 := pow_dvd_pow_of_dvd hqu 2
    have hcop_u2v2 : Nat.Coprime (u ^ 2) (v ^ 2) := (hcop_uv.pow_left 2).pow_right 2
    have hu2_dvd : u ^ 2 ∣ 2 * d := hcop_u2v2.dvd_of_dvd_mul_right ⟨A * B, huv_eq.symm⟩
    have hq2_2d : q ^ 2 ∣ 2 * d := dvd_trans hq2u hu2_dvd
    by_cases hq2 : q = 2
    · rw [hq2] at hqu hq2_2d
      rcases hqu with ⟨u', hu'⟩
      have hd2 : 2 ∣ d := by
        rcases hq2_2d with ⟨k, hk⟩
        norm_num at hk
        exact ⟨k, by omega⟩
      rcases hd2 with ⟨d', hd'⟩
      have hd'_odd : d' % 2 = 1 := by
        by_contra he
        have h4d : 2 ^ 2 ∣ d := ⟨d' / 2, by omega⟩
        exact hsqf 2 Nat.prime_two h4d
      have hv_odd : v % 2 = 1 := by
        by_contra he
        have h2g : 2 ∣ Nat.gcd u v :=
          Nat.dvd_gcd ⟨u', hu'⟩ (Nat.dvd_of_mod_eq_zero (by omega))
        rw [hcop_uv.gcd_eq_one] at h2g
        have := Nat.le_of_dvd Nat.one_pos h2g
        omega
      have hAB_even : 2 ∣ A * B := by
        rcases ppt_parity hcopAB hpythAB with ⟨hA2, _⟩ | ⟨_, hB2⟩
        · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hA2) B
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hB2) A
      have hred : u' ^ 2 * (A * B) = d' * v ^ 2 := by
        have h4 : 4 * (u' ^ 2 * (A * B)) = 4 * (d' * v ^ 2) := by
          calc 4 * (u' ^ 2 * (A * B)) = (2 * u') ^ 2 * (A * B) := by ring
            _ = u ^ 2 * (A * B) := by rw [← hu']
            _ = 2 * d * v ^ 2 := huv_eq
            _ = 2 * (2 * d') * v ^ 2 := by rw [hd']
            _ = 4 * (d' * v ^ 2) := by ring
        omega
      rcases hAB_even with ⟨k, hk⟩
      have hlhs_even : (u' ^ 2 * (A * B)) % 2 = 0 := by
        rw [hk]
        have : u' ^ 2 * (2 * k) = 2 * (u' ^ 2 * k) := by ring
        omega
      have hv2_odd : v ^ 2 % 2 = 1 := sq_odd_iff.mpr hv_odd
      have hrhs_odd : (d' * v ^ 2) % 2 = 1 := by
        rw [Nat.mul_mod, hd'_odd, hv2_odd]
      omega
    · have hcop_q2 : Nat.Coprime (q ^ 2) 2 := by
        have hq2c : Nat.Coprime q 2 :=
          hq.coprime_iff_not_dvd.mpr
            (fun h => hq2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h) hq.two_le))
        exact hq2c.pow_left 2
      have hq2d : q ^ 2 ∣ d := hcop_q2.dvd_of_dvd_mul_left hq2_2d
      exact hsqf q hq hq2d
  rw [hu1, one_pow, one_mul] at huv_eq
  exact ⟨A, B, C, v, hA_pos, hB_pos, hC_pos, hv_pos, hcopAB, hpythAB, huv_eq⟩

/- ### Quadratic-reciprocity killers in `ZMod p` -/

private lemma zmod_not_sq_neg_one {p a b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at h0
  have hb : p ∣ b := by
    by_contra hnb
    have hb0 : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).mp hnb
    have hmod : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
      have hinv : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hb0
      calc (-1 : ZMod p) = -(((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2) := by rw [hinv, one_pow]
        _ = (-((b : ZMod p) ^ 2)) * ((b : ZMod p)⁻¹) ^ 2 := by ring
        _ = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by rw [← hmod]
        _ = ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) := by ring
    exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hp4
  have ha2 : p ∣ a ^ 2 :=
    (Nat.dvd_add_left (dvd_trans hb (dvd_pow_self b two_ne_zero))).mp hdvd
  exact ⟨hp.dvd_of_dvd_pow ha2, hb⟩

private lemma zmod_not_sq_two {p a b : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hmod : (a : ZMod p) ^ 2 = 2 * (b : ZMod p) ^ 2) : p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnb
  have hb0 : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).mp hnb
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hinv : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hb0
    calc (2 : ZMod p) = 2 * ((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2 := by rw [hinv, one_pow, mul_one]
      _ = (2 * (b : ZMod p) ^ 2) * ((b : ZMod p)⁻¹) ^ 2 := by ring
      _ = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by rw [← hmod]
      _ = ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) := by ring
  have hp2 : p ≠ 2 := by omega
  have h8 := (ZMod.exists_sq_eq_two_iff (p := p) hp2).mp hsq
  omega

private lemma zmod_not_sq_neg_two {p a b : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hdvd : p ∣ a ^ 2 + 2 * b ^ 2) : p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((a ^ 2 + 2 * b ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at h0
  by_contra hnb
  have hb0 : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).mp hnb
  have hmod : (a : ZMod p) ^ 2 = -(2 * (b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hinv : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hb0
    calc (-2 : ZMod p) = -(2 * ((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2) := by
          rw [hinv, one_pow, mul_one]
      _ = (-(2 * (b : ZMod p) ^ 2)) * ((b : ZMod p)⁻¹) ^ 2 := by ring
      _ = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by rw [← hmod]
      _ = ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) := by ring
  have hp2 : p ≠ 2 := by omega
  have h8 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsq
  omega

/- ### Case 1: `d = 1` (Fermat's right triangle theorem) -/

private lemma no_ppt_one :
    ∀ C : ℕ, ¬ ∃ A B v : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < v ∧
      Nat.Coprime A B ∧ A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B = 2 * 1 * v ^ 2 := by
  intro C
  induction C using Nat.strong_induction_on with
  | h C ih =>
    rintro ⟨A, B, v, hA, hB, _, _, hcop, hpyth, hab⟩
    have hstep : ∀ A' B' : ℕ, 0 < A' → 0 < B' → Nat.Coprime A' B' →
        A' % 2 = 0 → B' % 2 = 1 → A' ^ 2 + B' ^ 2 = C ^ 2 → A' * B' = 2 * v ^ 2 → False := by
      intro A' B' hA' hB' hcop' hA2 hB2 hpyth' hab'
      obtain ⟨m, n, hn, hnm, hcop_mn, hpar, hAeq, hBeq, hCeq⟩ :=
        ppt_param hA' hB' hcop' hA2 hB2 hpyth'
      have h4 := four_factors_coprime hnm hcop_mn hpar
      have hprod : m * n * (m - n) * (m + n) = v ^ 2 := by
        have h2 : 2 * (m * n * (m - n) * (m + n)) = 2 * v ^ 2 := by
          calc 2 * (m * n * (m - n) * (m + n)) = (2 * m * n) * ((m - n) * (m + n)) := by ring
            _ = A' * B' := by rw [sub_mul_add_eq hnm.le, ← hAeq, ← hBeq]
            _ = 2 * v ^ 2 := hab'
        omega
      obtain ⟨a, b, c, e, hm, hn', hsub, hadd⟩ :=
        coprime4_mul_eq_sq hcop_mn h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 hprod
      obtain ⟨M, N, hM0, hN0, hcop_MN, hsum, hMN⟩ :=
        half_sum_diff_step hn hnm hcop_mn hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
      rw [hm] at hsum
      rw [hn'] at hMN
      have hb_even : 2 ∣ b := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨M * N, by rw [← hMN]; ring⟩
      rcases hb_even with ⟨v', hv'⟩
      have hMN' : M * N = 2 * 1 * v' ^ 2 := by
        have : 2 * (M * N) = 2 * (2 * 1 * v' ^ 2) := by
          calc 2 * (M * N) = 2 * M * N := by ring
            _ = (2 * v') ^ 2 := by rw [hMN, hv']
            _ = 2 * (2 * 1 * v' ^ 2) := by ring
        omega
      have ha0 : 0 < a := by
        by_contra h0; have : a = 0 := by omega
        rw [this, zero_pow two_ne_zero] at hsum
        have : 0 < M ^ 2 := Nat.pow_pos hM0
        omega
      have hv'0 : 0 < v' := by
        by_contra h0; have : v' = 0 := by omega
        rw [this, zero_pow two_ne_zero, mul_zero] at hMN'
        exact absurd hMN' (Nat.mul_pos hM0 hN0).ne'
      have ham : a ≤ m := by rw [hm]; exact Nat.le_self_pow two_ne_zero a
      have hmC : m < C := by
        have := Nat.le_self_pow two_ne_zero m
        have : 0 < n ^ 2 := Nat.pow_pos hn
        omega
      exact ih a (lt_of_le_of_lt ham hmC) ⟨M, N, v', hM0, hN0, ha0, hv'0, hcop_MN, hsum, hMN'⟩
    rcases ppt_parity hcop hpyth with ⟨hA2, hB2⟩ | ⟨hA2, hB2⟩
    · exact hstep A B hA hB hcop hA2 hB2 hpyth hab
    · exact hstep B A hB hA hcop.symm hB2 hA2 (by omega) (by rw [mul_comm, hab])

/- ### Case 2: `d = 2` -/

private lemma no_descent_two :
    ∀ m : ℕ, ¬ ∃ n a b c e : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      m = a ^ 2 ∧ n = 2 * b ^ 2 ∧ m - n = c ^ 2 ∧ m + n = e ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro ⟨n, a, b, c, e, hn, hnm, hcop, hpar, hm, hn', hsub, hadd⟩
    have h4 := four_factors_coprime hnm hcop hpar
    obtain ⟨M, N, hM0, hN0, hcop_MN, hsum, hMN⟩ :=
      half_sum_diff_step hn hnm hcop hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
    rw [hm] at hsum
    have hMNb : M * N = b ^ 2 := by
      have : 2 * (M * N) = 2 * b ^ 2 := by rw [← mul_assoc, hMN, hn']
      omega
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := coprime_mul_eq_sq hcop_MN hMNb
    have hstep : ∀ E O : ℕ, 0 < E → 0 < O → Nat.Coprime E O → E % 2 = 0 → O % 2 = 1 →
        E ^ 2 + O ^ 2 = a ^ 2 → (∃ t, E = t ^ 2) → (∃ s, O = s ^ 2) → False := by
      intro E O hE hO hcopEO hE2 hO2 hpyth ⟨t, ht⟩ ⟨s, hs⟩
      obtain ⟨r, s', hs'0, hs'r, hcop_rs, hpar_rs, hEeq, hOeq, haeq⟩ :=
        ppt_param hE hO hcopEO hE2 hO2 hpyth
      have hr_odd : r % 2 = 1 := by
        by_contra hre
        have hr0 : r % 2 = 0 := by omega
        have hs'1 : s' % 2 = 1 := by omega
        have hO4 : O % 4 = 1 := by
          have hs_odd : s % 2 = 1 := sq_odd_iff.mp (by rw [← hs]; exact hO2)
          have hO8 : O % 8 = 1 := by rw [hs]; exact odd_sq_mod_eight hs_odd
          omega
        have hr4 : r ^ 2 % 4 = 0 := by
          rcases Nat.dvd_of_mod_eq_zero hr0 with ⟨k, rfl⟩
          have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
          omega
        have hs4 : s' ^ 2 % 4 = 1 := by have := odd_sq_mod_eight hs'1; omega
        have hadd' : O + s' ^ 2 = r ^ 2 := by
          rw [hOeq]; exact Nat.sub_add_cancel (Nat.pow_le_pow_left hs'r.le 2)
        omega
      have hcop_r2s : Nat.Coprime r (2 * s') :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => by rcases h with ⟨k, hk⟩; omega)).symm.mul_right hcop_rs
      have hrs_sq : r * (2 * s') = t ^ 2 := by
        calc r * (2 * s') = 2 * r * s' := by ring
          _ = E := hEeq.symm
          _ = t ^ 2 := ht
      obtain ⟨⟨a', ha'⟩, ⟨t', ht'⟩⟩ := coprime_mul_eq_sq hcop_r2s hrs_sq
      have ht'2 : 2 ∣ t' := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨s', ht'.symm⟩
      rcases ht'2 with ⟨b', hb'⟩
      have hs'eq : s' = 2 * b' ^ 2 := by
        have : 2 * s' = 4 * b' ^ 2 := by rw [ht', hb']; ring
        omega
      have h4rs := four_factors_coprime hs'r hcop_rs hpar_rs
      have hdiff_sq : (r - s') * (r + s') = s ^ 2 := by
        rw [sub_mul_add_eq hs'r.le, ← hOeq, hs]
      obtain ⟨⟨c', hc'⟩, ⟨e', he'⟩⟩ := coprime_mul_eq_sq h4rs.2.2.2.2.1 hdiff_sq
      have hra : r < a := by
        have := Nat.le_self_pow two_ne_zero r
        have : 0 < s' ^ 2 := Nat.pow_pos hs'0
        omega
      have ham : a ≤ m := by rw [hm]; exact Nat.le_self_pow two_ne_zero a
      exact ih r (lt_of_lt_of_le hra ham)
        ⟨s', a', b', c', e', hs'0, hs'r, hcop_rs, hpar_rs, ha', hs'eq, hc', he'⟩
    rcases ppt_parity hcop_MN hsum with ⟨hM2, hN2⟩ | ⟨hM2, hN2⟩
    · exact hstep M N hM0 hN0 hcop_MN hM2 hN2 hsum ⟨u, hu⟩ ⟨w, hw⟩
    · exact hstep N M hN0 hM0 hcop_MN.symm hN2 hM2 (by omega) ⟨w, hw⟩ ⟨u, hu⟩

private lemma no_ppt_two {A B C v : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcop : Nat.Coprime A B) (hpyth : A ^ 2 + B ^ 2 = C ^ 2) (hab : A * B = 2 * 2 * v ^ 2) :
    False := by
  have hstep : ∀ A' B' : ℕ, 0 < A' → 0 < B' → Nat.Coprime A' B' →
      A' % 2 = 0 → B' % 2 = 1 → A' ^ 2 + B' ^ 2 = C ^ 2 → A' * B' = 4 * v ^ 2 → False := by
    intro A' B' hA' hB' hcop' hA2 hB2 hpyth' hab'
    obtain ⟨m, n, hn, hnm, hcop_mn, hpar, hAeq, hBeq, _⟩ :=
      ppt_param hA' hB' hcop' hA2 hB2 hpyth'
    have h4 := four_factors_coprime hnm hcop_mn hpar
    have hprod : m * n * (m - n) * (m + n) = 2 * v ^ 2 := by
      have h2 : 2 * (m * n * (m - n) * (m + n)) = 4 * v ^ 2 := by
        calc 2 * (m * n * (m - n) * (m + n)) = (2 * m * n) * ((m - n) * (m + n)) := by ring
          _ = A' * B' := by rw [sub_mul_add_eq hnm.le, ← hAeq, ← hBeq]
          _ = 4 * v ^ 2 := hab'
      omega
    rcases coprime4_mul_eq_prime_mul_sq Nat.prime_two
        hcop_mn h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 hprod with
      ⟨a, _, c, e, hm, _, hsub, hadd⟩ | ⟨a, b, c, e, hm, hn', hsub, hadd⟩ |
      ⟨_, _, c, _, _, _, hsub, _⟩ | ⟨_, _, _, e, _, _, _, hadd⟩
    · have hc4 : c ^ 2 % 4 = 1 := by
        have := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hsub]; exact h4.2.2.2.2.2.1)); omega
      have he4 : e ^ 2 % 4 = 1 := by
        have := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hadd]; exact h4.2.2.2.2.2.2)); omega
      have hsum4 : c ^ 2 + e ^ 2 = 4 * a ^ 2 := by omega
      omega
    · exact no_descent_two m ⟨n, a, b, c, e, hn, hnm, hcop_mn, hpar, hm, hn', hsub, hadd⟩
    · have := h4.2.2.2.2.2.1; omega
    · have := h4.2.2.2.2.2.2; omega
  rcases ppt_parity hcop hpyth with ⟨hA2, hB2⟩ | ⟨hA2, hB2⟩
  · exact hstep A B hA hB hcop hA2 hB2 hpyth hab
  · exact hstep B A hB hA hcop.symm hB2 hA2 (by omega) (by rw [mul_comm, hab])

/- ### Case 3: `d = p` prime with `p ≡ 3 (mod 8)` -/

private lemma kill_p3_a {p m n a c e : ℕ} (hp8 : p % 8 = 3) (hnm : n < m)
    (hm : m = p * a ^ 2) (hsub : m - n = c ^ 2) (hadd : m + n = e ^ 2)
    (hsub_odd : (m - n) % 2 = 1) (hadd_odd : (m + n) % 2 = 1) : False := by
  have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hsub]; exact hsub_odd))
  have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hadd]; exact hadd_odd))
  have h2m : c ^ 2 + e ^ 2 = 2 * (p * a ^ 2) := by omega
  have hpa : (p * a ^ 2) % 4 = 1 := by omega
  have ha4 := sq_mod_four a
  rw [Nat.mul_mod] at hpa
  have hp4 : p % 4 = 3 := by omega
  rw [hp4] at hpa
  rcases ha4 with h | h <;> rw [h] at hpa <;> omega

private lemma kill_p3_c {p m n a c e : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hnm : n < m)
    (hcop : Nat.Coprime m n) (hm : m = a ^ 2)
    (hsub : m - n = p * c ^ 2) (hadd : m + n = e ^ 2) : False := by
  have h2a : e ^ 2 + p * c ^ 2 = 2 * a ^ 2 := by omega
  have hmod : (e : ZMod p) ^ 2 = 2 * (a : ZMod p) ^ 2 := by
    have hz : ((e ^ 2 + p * c ^ 2 : ℕ) : ZMod p) = ((2 * a ^ 2 : ℕ) : ZMod p) :=
      congr_arg Nat.cast h2a
    push_cast at hz
    rw [ZMod.natCast_self, zero_mul, add_zero] at hz
    exact hz
  have hpa : p ∣ a := zmod_not_sq_two hp (Or.inl hp8) hmod
  have hpm : p ∣ m := by rw [hm]; exact dvd_trans hpa (dvd_pow_self a two_ne_zero)
  have hpsub : p ∣ m - n := ⟨c ^ 2, hsub⟩
  have hpn : p ∣ n := (Nat.dvd_add_right hpsub).mp (by rwa [Nat.sub_add_cancel hnm.le])
  exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpm hpn)

private lemma kill_p3_d {p m n a b e : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hcop : Nat.Coprime m n) (hm : m = a ^ 2) (hn : n = b ^ 2) (hadd : m + n = p * e ^ 2) :
    False := by
  have hdvd : p ∣ a ^ 2 + b ^ 2 := ⟨e ^ 2, by omega⟩
  obtain ⟨hpa, hpb⟩ := zmod_not_sq_neg_one hp (by omega) hdvd
  have hpm : p ∣ m := by rw [hm]; exact dvd_trans hpa (dvd_pow_self a two_ne_zero)
  have hpn : p ∣ n := by rw [hn]; exact dvd_trans hpb (dvd_pow_self b two_ne_zero)
  exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpm hpn)

private lemma no_descent_p3 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ∀ m : ℕ, ¬ ∃ n a b c e : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      m = a ^ 2 ∧ n = p * b ^ 2 ∧ m - n = c ^ 2 ∧ m + n = e ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro ⟨n, a, b, c, e, hn, hnm, hcop, hpar, hm, hn', hsub, hadd⟩
    have h4 := four_factors_coprime hnm hcop hpar
    have hc8 : c ^ 2 % 8 = 1 :=
      odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hsub]; exact h4.2.2.2.2.2.1))
    have he8 : e ^ 2 % 8 = 1 :=
      odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hadd]; exact h4.2.2.2.2.2.2))
    have ha_odd : a % 2 = 1 := by
      have h2a : c ^ 2 + e ^ 2 = 2 * a ^ 2 := by omega
      exact sq_odd_iff.mp (by omega)
    have hm_odd : m % 2 = 1 := by rw [hm]; exact sq_odd_iff.mpr ha_odd
    have hn_even : n % 2 = 0 := by omega
    have hb_even : 2 ∣ b := by
      have h2n : 2 ∣ p * b ^ 2 := by rw [← hn']; exact Nat.dvd_of_mod_eq_zero hn_even
      have h2b2 : 2 ∣ b ^ 2 := (Nat.prime_two.dvd_mul.mp h2n).resolve_left
        (fun h => by rcases h with ⟨k, hk⟩; omega)
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2b2
    rcases hb_even with ⟨b', hb'⟩
    obtain ⟨M, N, hM0, hN0, hcop_MN, hsum, hMN⟩ :=
      half_sum_diff_step hn hnm hcop hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
    rw [hm] at hsum
    have hMNp : M * N = 2 * p * b' ^ 2 := by
      have : 2 * (M * N) = 2 * (2 * p * b' ^ 2) := by
        calc 2 * (M * N) = 2 * M * N := by ring
          _ = n := hMN
          _ = p * (2 * b') ^ 2 := by rw [hn', hb']
          _ = 2 * (2 * p * b' ^ 2) := by ring
      omega
    have hstep : ∀ E O : ℕ, 0 < E → 0 < O → Nat.Coprime E O → E % 2 = 0 → O % 2 = 1 →
        E ^ 2 + O ^ 2 = a ^ 2 → E * O = 2 * p * b' ^ 2 → False := by
      intro E O hE hO hcopEO hE2 hO2 hpyth hEO
      obtain ⟨r, s, hs0, hsr, hcop_rs, hpar_rs, hEeq, hOeq, haeq⟩ :=
        ppt_param hE hO hcopEO hE2 hO2 hpyth
      have h4rs := four_factors_coprime hsr hcop_rs hpar_rs
      rcases Nat.dvd_of_mod_eq_zero hE2 with ⟨E', hE'⟩
      have hE'O : E' * O = p * b' ^ 2 := by
        have : 2 * (E' * O) = 2 * (p * b' ^ 2) := by
          calc 2 * (E' * O) = (2 * E') * O := by ring
            _ = E * O := by rw [← hE']
            _ = 2 * (p * b' ^ 2) := by rw [hEO]; ring
        omega
      have hcopE'O : Nat.Coprime E' O := hcopEO.coprime_dvd_left ⟨2, by rw [hE', mul_comm]⟩
      rcases coprime_mul_eq_prime_mul_sq hp hcopE'O hE'O with
        ⟨u, w, hE'u, hOw⟩ | ⟨u, w, hE'u, hOw⟩
      · have hrs : r * s = p * u ^ 2 := by
          have : 2 * (r * s) = 2 * (p * u ^ 2) := by
            rw [← mul_assoc, ← hEeq, hE', hE'u]
          omega
        have hdiff_sq : (r - s) * (r + s) = w ^ 2 := by
          rw [sub_mul_add_eq hsr.le, ← hOeq, hOw]
        obtain ⟨⟨c', hc'⟩, ⟨e', he'⟩⟩ := coprime_mul_eq_sq h4rs.2.2.2.2.1 hdiff_sq
        rcases coprime_mul_eq_prime_mul_sq hp hcop_rs hrs with
          ⟨x, _, hr, _⟩ | ⟨x, y, hr, hs'⟩
        · exact kill_p3_a hp8 hsr hr hc' he' h4rs.2.2.2.2.2.1 h4rs.2.2.2.2.2.2
        · have hra : r < a := by
            have := Nat.le_self_pow two_ne_zero r
            have : 0 < s ^ 2 := Nat.pow_pos hs0
            omega
          have ham : a ≤ m := by rw [hm]; exact Nat.le_self_pow two_ne_zero a
          exact ih r (lt_of_lt_of_le hra ham)
            ⟨s, x, y, c', e', hs0, hsr, hcop_rs, hpar_rs, hr, hs', hc', he'⟩
      · have hrs : r * s = u ^ 2 := by
          have : 2 * (r * s) = 2 * u ^ 2 := by
            rw [← mul_assoc, ← hEeq, hE', hE'u]
          omega
        obtain ⟨⟨x, hr⟩, ⟨y, hs'⟩⟩ := coprime_mul_eq_sq hcop_rs hrs
        have hdiff_sq : (r - s) * (r + s) = p * w ^ 2 := by
          rw [sub_mul_add_eq hsr.le, ← hOeq, hOw]
        rcases coprime_mul_eq_prime_mul_sq hp h4rs.2.2.2.2.1 hdiff_sq with
          ⟨c', e', hc', he'⟩ | ⟨_, e', _, he'⟩
        · exact kill_p3_c hp hp8 hsr hcop_rs hr hc' he'
        · exact kill_p3_d hp hp8 hcop_rs hr hs' he'
    rcases ppt_parity hcop_MN hsum with ⟨hM2, hN2⟩ | ⟨hM2, hN2⟩
    · exact hstep M N hM0 hN0 hcop_MN hM2 hN2 hsum hMNp
    · exact hstep N M hN0 hM0 hcop_MN.symm hN2 hM2 (by omega) (by rw [mul_comm]; exact hMNp)

private lemma no_ppt_p3 {p A B C v : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B)
    (hpyth : A ^ 2 + B ^ 2 = C ^ 2) (hab : A * B = 2 * p * v ^ 2) : False := by
  have hstep : ∀ A' B' : ℕ, 0 < A' → 0 < B' → Nat.Coprime A' B' →
      A' % 2 = 0 → B' % 2 = 1 → A' ^ 2 + B' ^ 2 = C ^ 2 → A' * B' = 2 * p * v ^ 2 → False := by
    intro A' B' hA' hB' hcop' hA2 hB2 hpyth' hab'
    obtain ⟨m, n, hn, hnm, hcop_mn, hpar, hAeq, hBeq, _⟩ :=
      ppt_param hA' hB' hcop' hA2 hB2 hpyth'
    have h4 := four_factors_coprime hnm hcop_mn hpar
    have hprod : m * n * (m - n) * (m + n) = p * v ^ 2 := by
      have h2 : 2 * (m * n * (m - n) * (m + n)) = 2 * (p * v ^ 2) := by
        calc 2 * (m * n * (m - n) * (m + n)) = (2 * m * n) * ((m - n) * (m + n)) := by ring
          _ = A' * B' := by rw [sub_mul_add_eq hnm.le, ← hAeq, ← hBeq]
          _ = 2 * (p * v ^ 2) := by rw [hab']; ring
      omega
    rcases coprime4_mul_eq_prime_mul_sq hp
        hcop_mn h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 hprod with
      ⟨a, _, c, e, hm, _, hsub, hadd⟩ | ⟨a, b, c, e, hm, hn', hsub, hadd⟩ |
      ⟨a, _, c, e, hm, _, hsub, hadd⟩ | ⟨a, b, _, e, hm, hn', _, hadd⟩
    · exact kill_p3_a hp8 hnm hm hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
    · exact no_descent_p3 hp hp8 m ⟨n, a, b, c, e, hn, hnm, hcop_mn, hpar, hm, hn', hsub, hadd⟩
    · exact kill_p3_c hp hp8 hnm hcop_mn hm hsub hadd
    · exact kill_p3_d hp hp8 hcop_mn hm hn' hadd
  rcases ppt_parity hcop hpyth with ⟨hA2, hB2⟩ | ⟨hA2, hB2⟩
  · exact hstep A B hA hB hcop hA2 hB2 hpyth hab
  · exact hstep B A hB hA hcop.symm hB2 hA2 (by omega) (by rw [mul_comm]; exact hab)

/- ### Case 4: `d = 2 * p` where `p` is prime with `p ≡ 5 (mod 8)` -/

private lemma kill_2p5_even_m {m n c e : ℕ} (hnm : n < m) (hm2 : m % 2 = 0)
    (hsub : m - n = c ^ 2) (hadd : m + n = e ^ 2)
    (hsub_odd : (m - n) % 2 = 1) (hadd_odd : (m + n) % 2 = 1) : False := by
  have hc4 : c ^ 2 % 4 = 1 := by
    have := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hsub]; exact hsub_odd)); omega
  have he4 : e ^ 2 % 4 = 1 := by
    have := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hadd]; exact hadd_odd)); omega
  have h2m : c ^ 2 + e ^ 2 = 2 * m := by omega
  omega

private lemma kill_2p5_sub5 {p m n a b c e : ℕ} (hp8 : p % 8 = 5) (hnm : n < m)
    (hm_odd : m % 2 = 1) (hm : m = p * a ^ 2) (hn : n = 2 * b ^ 2)
    (hsub : m - n = c ^ 2) (hadd : m + n = e ^ 2)
    (hsub_odd : (m - n) % 2 = 1) (hadd_odd : (m + n) % 2 = 1) : False := by
  have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hsub]; exact hsub_odd))
  have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight (sq_odd_iff.mp (by rw [← hadd]; exact hadd_odd))
  have h4b : c ^ 2 + 4 * b ^ 2 = e ^ 2 := by omega
  have hb_even : b % 2 = 0 := by
    by_contra hbo
    have hb8 : b ^ 2 % 8 = 1 := odd_sq_mod_eight (by omega)
    omega
  have hn8 : n % 8 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero hb_even with ⟨b', rfl⟩
    have : n = 8 * b' ^ 2 := by rw [hn]; ring
    omega
  have ha_odd : a % 2 = 1 := by
    by_contra hae
    rcases Nat.dvd_of_mod_eq_zero (by omega : a % 2 = 0) with ⟨a', rfl⟩
    have : m = 2 * (2 * p * a' ^ 2) := by rw [hm]; ring
    omega
  have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha_odd
  have hm8 : m % 8 = 5 := by
    rw [hm, Nat.mul_mod, hp8, ha8]
  have hcnm : c ^ 2 + n = m := by omega
  omega

private lemma kill_2p5_diff {p m n a b c : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) (hnm : n < m)
    (hcop : Nat.Coprime m n)
    (hmn : (m = 2 * a ^ 2 ∧ n = b ^ 2) ∨ (m = a ^ 2 ∧ n = 2 * b ^ 2))
    (hsub : m - n = p * c ^ 2) : False := by
  have hadd : n + p * c ^ 2 = m := by omega
  have hpsub : p ∣ m - n := ⟨c ^ 2, hsub⟩
  rcases hmn with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · have hmod : (b : ZMod p) ^ 2 = 2 * (a : ZMod p) ^ 2 := by
      have hz : ((b ^ 2 + p * c ^ 2 : ℕ) : ZMod p) = ((2 * a ^ 2 : ℕ) : ZMod p) :=
        congr_arg Nat.cast (by omega)
      push_cast at hz
      rw [ZMod.natCast_self, zero_mul, add_zero] at hz
      exact hz
    have hpa : p ∣ a := zmod_not_sq_two hp (Or.inr hp8) hmod
    have hpm : p ∣ m := by rw [hm]; exact dvd_mul_of_dvd_right (dvd_trans hpa (dvd_pow_self a two_ne_zero)) 2
    have hpn : p ∣ n := (Nat.dvd_add_right hpsub).mp (by rwa [Nat.sub_add_cancel hnm.le])
    exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpm hpn)
  · have hmod : (a : ZMod p) ^ 2 = 2 * (b : ZMod p) ^ 2 := by
      have hz : ((2 * b ^ 2 + p * c ^ 2 : ℕ) : ZMod p) = ((a ^ 2 : ℕ) : ZMod p) :=
        congr_arg Nat.cast (by omega)
      push_cast at hz
      rw [ZMod.natCast_self, zero_mul, add_zero] at hz
      exact hz.symm
    have hpb : p ∣ b := zmod_not_sq_two hp (Or.inr hp8) hmod
    have hpn : p ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (dvd_trans hpb (dvd_pow_self b two_ne_zero)) 2
    have hpm : p ∣ m := by rw [← Nat.sub_add_cancel hnm.le]; exact dvd_add hpsub hpn
    exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpm hpn)

private lemma kill_2p5_sum {p m n a b e : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hcop : Nat.Coprime m n)
    (hmn : (m = 2 * a ^ 2 ∧ n = b ^ 2) ∨ (m = a ^ 2 ∧ n = 2 * b ^ 2))
    (hadd : m + n = p * e ^ 2) : False := by
  have hpadd : p ∣ m + n := ⟨e ^ 2, hadd⟩
  rcases hmn with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · have hdvd : p ∣ b ^ 2 + 2 * a ^ 2 := ⟨e ^ 2, by omega⟩
    have hpa : p ∣ a := zmod_not_sq_neg_two hp hp8 hdvd
    have hpm : p ∣ m := by rw [hm]; exact dvd_mul_of_dvd_right (dvd_trans hpa (dvd_pow_self a two_ne_zero)) 2
    have hpn : p ∣ n := (Nat.dvd_add_right hpm).mp hpadd
    exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpm hpn)
  · have hdvd : p ∣ a ^ 2 + 2 * b ^ 2 := ⟨e ^ 2, by omega⟩
    have hpb : p ∣ b := zmod_not_sq_neg_two hp hp8 hdvd
    have hpn : p ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (dvd_trans hpb (dvd_pow_self b two_ne_zero)) 2
    have hpm : p ∣ m := (Nat.dvd_add_left hpn).mp hpadd
    exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpm hpn)

private lemma no_descent_2p5 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    ∀ m : ℕ, ¬ ∃ n a b c e : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      m = a ^ 2 ∧ n = 2 * p * b ^ 2 ∧ m - n = c ^ 2 ∧ m + n = e ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro ⟨n, a, b, c, e, hn, hnm, hcop, hpar, hm, hn', hsub, hadd⟩
    have h4 := four_factors_coprime hnm hcop hpar
    obtain ⟨M, N, hM0, hN0, hcop_MN, hsum, hMN⟩ :=
      half_sum_diff_step hn hnm hcop hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
    rw [hm] at hsum
    have hMNp : M * N = p * b ^ 2 := by
      have : 2 * (M * N) = 2 * (p * b ^ 2) := by
        calc 2 * (M * N) = 2 * M * N := by ring
          _ = n := hMN
          _ = 2 * (p * b ^ 2) := by rw [hn']; ring
      omega
    have hstep : ∀ E O : ℕ, 0 < E → 0 < O → Nat.Coprime E O → E % 2 = 0 → O % 2 = 1 →
        E ^ 2 + O ^ 2 = a ^ 2 → E * O = p * b ^ 2 → False := by
      intro E O hE hO hcopEO hE2 hO2 hpyth hEO
      obtain ⟨r, s, hs0, hsr, hcop_rs, hpar_rs, hEeq, hOeq, haeq⟩ :=
        ppt_param hE hO hcopEO hE2 hO2 hpyth
      have h4rs := four_factors_coprime hsr hcop_rs hpar_rs
      rcases coprime_mul_eq_prime_mul_sq hp hcopEO hEO with
        ⟨u, w, hEu, hOw⟩ | ⟨u, w, hEu, hOw⟩
      · have hu_even : 2 ∣ u := by
          have h2E : 2 ∣ p * u ^ 2 := by rw [← hEu]; exact Nat.dvd_of_mod_eq_zero hE2
          have h2u2 : 2 ∣ u ^ 2 := (Nat.prime_two.dvd_mul.mp h2E).resolve_left
            (fun h => by rcases h with ⟨k, hk⟩; omega)
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2u2
        rcases hu_even with ⟨u', hu'⟩
        have hrs : r * s = 2 * p * u' ^ 2 := by
          have : 2 * (r * s) = 2 * (2 * p * u' ^ 2) := by
            calc 2 * (r * s) = 2 * r * s := by ring
              _ = E := hEeq.symm
              _ = p * (2 * u') ^ 2 := by rw [hEu, hu']
              _ = 2 * (2 * p * u' ^ 2) := by ring
          omega
        have hr_odd : r % 2 = 1 := by
          by_contra hre
          have hr0 : r % 2 = 0 := by omega
          have hs1 : s % 2 = 1 := by omega
          have hO4 : O % 4 = 1 := by
            have hw1 : w % 2 = 1 := sq_odd_iff.mp (by rw [← hOw]; exact hO2)
            have hO8 : O % 8 = 1 := by rw [hOw]; exact odd_sq_mod_eight hw1
            omega
          have hr4 : r ^ 2 % 4 = 0 := by
            rcases Nat.dvd_of_mod_eq_zero hr0 with ⟨k, rfl⟩
            have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
            omega
          have hs4 : s ^ 2 % 4 = 1 := by have := odd_sq_mod_eight hs1; omega
          have hadd' : O + s ^ 2 = r ^ 2 := by
            rw [hOeq]; exact Nat.sub_add_cancel (Nat.pow_le_pow_left hsr.le 2)
          omega
        have hs_even : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hs_even with ⟨s', hs'⟩
        have hrs' : r * s' = p * u' ^ 2 := by
          have : 2 * (r * s') = 2 * (p * u' ^ 2) := by
            calc 2 * (r * s') = r * (2 * s') := by ring
              _ = r * s := by rw [← hs']
              _ = 2 * (p * u' ^ 2) := by rw [hrs]; ring
          omega
        have hcop_rs' : Nat.Coprime r s' := hcop_rs.coprime_dvd_right ⟨2, by rw [hs', mul_comm]⟩
        have hdiff_sq : (r - s) * (r + s) = w ^ 2 := by
          rw [sub_mul_add_eq hsr.le, ← hOeq, hOw]
        obtain ⟨⟨c', hc'⟩, ⟨e', he'⟩⟩ := coprime_mul_eq_sq h4rs.2.2.2.2.1 hdiff_sq
        rcases coprime_mul_eq_prime_mul_sq hp hcop_rs' hrs' with
          ⟨x, y, hr, hs'y⟩ | ⟨x, y, hr, hs'y⟩
        · exact kill_2p5_sub5 hp8 hsr hr_odd hr (by rw [hs', hs'y]) hc' he'
            h4rs.2.2.2.2.2.1 h4rs.2.2.2.2.2.2
        · have hra : r < a := by
            have := Nat.le_self_pow two_ne_zero r
            have : 0 < s ^ 2 := Nat.pow_pos hs0
            omega
          have ham : a ≤ m := by rw [hm]; exact Nat.le_self_pow two_ne_zero a
          exact ih r (lt_of_lt_of_le hra ham) ⟨s, x, y, c', e', hs0, hsr, hcop_rs, hpar_rs, hr,
            by rw [hs', hs'y]; ring, hc', he'⟩
      · have hu_even : 2 ∣ u := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
          (by rw [← hEu]; exact Nat.dvd_of_mod_eq_zero hE2)
        rcases hu_even with ⟨u', hu'⟩
        have hrs : r * s = 2 * u' ^ 2 := by
          have : 2 * (r * s) = 2 * (2 * u' ^ 2) := by
            calc 2 * (r * s) = 2 * r * s := by ring
              _ = E := hEeq.symm
              _ = (2 * u') ^ 2 := by rw [hEu, hu']
              _ = 2 * (2 * u' ^ 2) := by ring
          omega
        have hdiff_sq : (r - s) * (r + s) = p * w ^ 2 := by
          rw [sub_mul_add_eq hsr.le, ← hOeq, hOw]
        rcases coprime_mul_eq_prime_mul_sq Nat.prime_two hcop_rs hrs with
          ⟨x, y, hr, hs'⟩ | ⟨x, y, hr, hs'⟩
        · rcases coprime_mul_eq_prime_mul_sq hp h4rs.2.2.2.2.1 hdiff_sq with
            ⟨c', _, hc', _⟩ | ⟨_, e', _, he'⟩
          · exact kill_2p5_diff hp hp8 hsr hcop_rs (Or.inl ⟨hr, hs'⟩) hc'
          · exact kill_2p5_sum hp hp8 hcop_rs (Or.inl ⟨hr, hs'⟩) he'
        · rcases coprime_mul_eq_prime_mul_sq hp h4rs.2.2.2.2.1 hdiff_sq with
            ⟨c', _, hc', _⟩ | ⟨_, e', _, he'⟩
          · exact kill_2p5_diff hp hp8 hsr hcop_rs (Or.inr ⟨hr, hs'⟩) hc'
          · exact kill_2p5_sum hp hp8 hcop_rs (Or.inr ⟨hr, hs'⟩) he'
    rcases ppt_parity hcop_MN hsum with ⟨hM2, hN2⟩ | ⟨hM2, hN2⟩
    · exact hstep M N hM0 hN0 hcop_MN hM2 hN2 hsum hMNp
    · exact hstep N M hN0 hM0 hcop_MN.symm hN2 hM2 (by omega) (by rw [mul_comm]; exact hMNp)

private lemma no_ppt_2p5 {p A B C v : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B)
    (hpyth : A ^ 2 + B ^ 2 = C ^ 2) (hab : A * B = 2 * (2 * p) * v ^ 2) : False := by
  have hstep : ∀ A' B' : ℕ, 0 < A' → 0 < B' → Nat.Coprime A' B' →
      A' % 2 = 0 → B' % 2 = 1 → A' ^ 2 + B' ^ 2 = C ^ 2 → A' * B' = 4 * p * v ^ 2 → False := by
    intro A' B' hA' hB' hcop' hA2 hB2 hpyth' hab'
    obtain ⟨m, n, hn, hnm, hcop_mn, hpar, hAeq, hBeq, _⟩ :=
      ppt_param hA' hB' hcop' hA2 hB2 hpyth'
    have h4 := four_factors_coprime hnm hcop_mn hpar
    have hprod : m * n * (m - n) * (m + n) = 2 * p * v ^ 2 := by
      have h2 : 2 * (m * n * (m - n) * (m + n)) = 2 * (2 * p * v ^ 2) := by
        calc 2 * (m * n * (m - n) * (m + n)) = (2 * m * n) * ((m - n) * (m + n)) := by ring
          _ = A' * B' := by rw [sub_mul_add_eq hnm.le, ← hAeq, ← hBeq]
          _ = 2 * (2 * p * v ^ 2) := by rw [hab']; ring
      omega
    by_cases hm2 : m % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero hm2 with ⟨m', hm'⟩
      have hprod' : m' * n * (m - n) * (m + n) = p * v ^ 2 := by
        have : 2 * (m' * n * (m - n) * (m + n)) = 2 * (p * v ^ 2) := by
          calc 2 * (m' * n * (m - n) * (m + n)) = (2 * m') * n * (m - n) * (m + n) := by ring
            _ = m * n * (m - n) * (m + n) := by rw [← hm']
            _ = 2 * (p * v ^ 2) := by rw [hprod]; ring
        omega
      have hdm : m' ∣ m := ⟨2, by rw [hm', mul_comm]⟩
      rcases coprime4_mul_eq_prime_mul_sq hp (hcop_mn.coprime_dvd_left hdm)
          (h4.1.coprime_dvd_left hdm) (h4.2.1.coprime_dvd_left hdm)
          h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 hprod' with
        ⟨_, _, c, e, _, _, hsub, hadd⟩ | ⟨_, _, c, e, _, _, hsub, hadd⟩ |
        ⟨a, b, c, _, hm'a, hnb, hsub, _⟩ | ⟨a, b, _, e, hm'a, hnb, _, hadd⟩
      · exact kill_2p5_even_m hnm hm2 hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
      · exact kill_2p5_even_m hnm hm2 hsub hadd h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
      · exact kill_2p5_diff hp hp8 hnm hcop_mn (Or.inl ⟨by rw [hm', hm'a], hnb⟩) hsub
      · exact kill_2p5_sum hp hp8 hcop_mn (Or.inl ⟨by rw [hm', hm'a], hnb⟩) hadd
    · have hm1 : m % 2 = 1 := by omega
      have hn2 : n % 2 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero hn2 with ⟨n', hn'⟩
      have hprod' : m * n' * (m - n) * (m + n) = p * v ^ 2 := by
        have : 2 * (m * n' * (m - n) * (m + n)) = 2 * (p * v ^ 2) := by
          calc 2 * (m * n' * (m - n) * (m + n)) = m * (2 * n') * (m - n) * (m + n) := by ring
            _ = m * n * (m - n) * (m + n) := by rw [← hn']
            _ = 2 * (p * v ^ 2) := by rw [hprod]; ring
        omega
      have hdn : n' ∣ n := ⟨2, by rw [hn', mul_comm]⟩
      rcases coprime4_mul_eq_prime_mul_sq hp (hcop_mn.coprime_dvd_right hdn) h4.1 h4.2.1
          (h4.2.2.1.coprime_dvd_left hdn) (h4.2.2.2.1.coprime_dvd_left hdn) h4.2.2.2.2.1 hprod' with
        ⟨a, b, c, e, hma, hn'b, hsub, hadd⟩ | ⟨a, b, c, e, hma, hn'b, hsub, hadd⟩ |
        ⟨a, b, c, _, hma, hn'b, hsub, _⟩ | ⟨a, b, _, e, hma, hn'b, _, hadd⟩
      · exact kill_2p5_sub5 hp8 hnm hm1 hma (by rw [hn', hn'b]) hsub hadd
          h4.2.2.2.2.2.1 h4.2.2.2.2.2.2
      · exact no_descent_2p5 hp hp8 m ⟨n, a, b, c, e, hn, hnm, hcop_mn, hpar, hma,
          by rw [hn', hn'b]; ring, hsub, hadd⟩
      · exact kill_2p5_diff hp hp8 hnm hcop_mn (Or.inr ⟨hma, by rw [hn', hn'b]⟩) hsub
      · exact kill_2p5_sum hp hp8 hcop_mn (Or.inr ⟨hma, by rw [hn', hn'b]⟩) hadd
  rcases ppt_parity hcop hpyth with ⟨hA2, hB2⟩ | ⟨hA2, hB2⟩
  · exact hstep A B hA hB hcop hA2 hB2 hpyth (by rw [hab]; ring)
  · exact hstep B A hB hA hcop.symm hB2 hA2 (by omega) (by rw [mul_comm, hab]; ring)

/- ### Squarefree verification for the four families -/

private lemma sqf_one (q : ℕ) (hq : q.Prime) : ¬ q ^ 2 ∣ 1 := by
  intro h
  have := Nat.le_of_dvd Nat.one_pos h
  nlinarith [hq.two_le]

private lemma sqf_two (q : ℕ) (hq : q.Prime) : ¬ q ^ 2 ∣ 2 := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  nlinarith [hq.two_le]

private lemma sqf_prime {p : ℕ} (hp : p.Prime) (q : ℕ) (hq : q.Prime) : ¬ q ^ 2 ∣ p := by
  intro h
  have hqp : q ∣ p := dvd_trans (dvd_pow_self q two_ne_zero) h
  have heq : q = p := (hp.dvd_iff_eq hq.ne_one).mp hqp |>.symm
  rw [heq] at h
  have := Nat.le_of_dvd hp.pos h
  nlinarith [hp.two_le]

private lemma sqf_two_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (q : ℕ) (hq : q.Prime) :
    ¬ q ^ 2 ∣ 2 * p := by
  intro h
  have hq_2p : q ∣ 2 * p := dvd_trans (dvd_pow_self q two_ne_zero) h
  rcases hq.dvd_mul.mp hq_2p with hq_2 | hq_p
  · have heq : q = 2 := (Nat.prime_two.dvd_iff_eq hq.ne_one).mp hq_2 |>.symm
    rw [heq] at h
    rcases h with ⟨k, hk⟩
    have h2p : 2 ∣ p := ⟨k, by omega⟩
    have := (hp.dvd_iff_eq (by omega)).mp h2p
    exact hp2 this
  · have heq : q = p := (hp.dvd_iff_eq hq.ne_one).mp hq_p |>.symm
    rw [heq] at h
    rcases h with ⟨k, hk⟩
    have hp2' : p * k = 2 := by
      have : p * (p * k) = p * 2 := by rw [← mul_assoc, ← sq, ← hk, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have := Nat.le_of_dvd (by omega) ⟨k, hp2'.symm⟩
    have := hp.two_le
    omega

end CongruentNumberDescentH3

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H3 := by
  intro d hd P
  rcases P with _ | ⟨x, y, hns⟩
  · exact nsmul_zero 2
  rw [CongruentNumberDescentH3.two_nsmul_some_eq_zero_iff]
  by_contra hy
  have heq : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x :=
    (CongruentNumberDescentH3.E_equation_iff d x y).mp hns.1
  rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
  · obtain ⟨a, b, c, ha, hb, hc, hpyth, hab⟩ :=
      CongruentNumberDescentH3.curve_to_rat_triangle (by omega) hy heq
    obtain ⟨A, B, C, v, hA, hB, hC, hv, hcop, hpyth', hab'⟩ :=
      CongruentNumberDescentH3.rat_triangle_to_ppt CongruentNumberDescentH3.sqf_one
        ha hb hc hpyth hab
    exact CongruentNumberDescentH3.no_ppt_one C ⟨A, B, v, hA, hB, hC, hv, hcop, hpyth', hab'⟩
  · obtain ⟨a, b, c, ha, hb, hc, hpyth, hab⟩ :=
      CongruentNumberDescentH3.curve_to_rat_triangle (by omega) hy heq
    obtain ⟨A, B, C, v, hA, hB, _, _, hcop, hpyth', hab'⟩ :=
      CongruentNumberDescentH3.rat_triangle_to_ppt CongruentNumberDescentH3.sqf_two
        ha hb hc hpyth hab
    exact CongruentNumberDescentH3.no_ppt_two hA hB hcop hpyth' hab'
  · obtain ⟨a, b, c, ha, hb, hc, hpyth, hab⟩ :=
      CongruentNumberDescentH3.curve_to_rat_triangle hp.pos hy heq
    obtain ⟨A, B, C, v, hA, hB, _, _, hcop, hpyth', hab'⟩ :=
      CongruentNumberDescentH3.rat_triangle_to_ppt (CongruentNumberDescentH3.sqf_prime hp)
        ha hb hc hpyth hab
    exact CongruentNumberDescentH3.no_ppt_p3 hp hp8 hA hB hcop hpyth' hab'
  · obtain ⟨a, b, c, ha, hb, hc, hpyth, hab⟩ :=
      CongruentNumberDescentH3.curve_to_rat_triangle (by omega) hy heq
    obtain ⟨A, B, C, v, hA, hB, _, _, hcop, hpyth', hab'⟩ :=
      CongruentNumberDescentH3.rat_triangle_to_ppt
        (CongruentNumberDescentH3.sqf_two_prime hp (by omega)) ha hb hc hpyth hab
    exact CongruentNumberDescentH3.no_ppt_2p5 hp hp8 hA hB hcop hpyth' hab'

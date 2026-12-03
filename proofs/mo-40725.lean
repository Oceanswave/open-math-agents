import OMAStatements.S_mo_40725
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-40725`

Proves that for `r` general points in `ℙⁿ` (`n ≥ 1`, `r ≥ 1`), if `m₀ ≥ 0` and the linear
system `|dH - ∑ mⱼ Eⱼ|` is nonempty, then a general member does not vanish to order `≥ m₀ + 1`
at the first point `p₀`.

1. Using the explicit binomial formula for Taylor coefficients of homogeneous degree-`d`
   polynomials, `InSystem d m v f` and the augmented system with `m₀ + 1` at `p₀` correspond to
   kernels of polynomial matrices `MA` and `MB` over `P = MvPolynomial (Fin r × Fin (n + 1)) ℂ`.
2. Let `rA ≤ rB` be the maximal sizes of nonzero square minors of `MA` and `MB` over `P`.
   - If `rA = |Mon n d|`, the maximal minor `F` of `MA` forces the system to be trivial when `F(v) ≠ 0`.
   - If `rA < rB`, the maximal minor `F` of `MB` forces `ker MA(v) ⊋ ker MB(v)` when `F(v) ≠ 0`
     (proved via block Schur-complement row reduction and dimension count).
   - The case `rA = rB < |Mon n d|` is impossible: specializing `v₁, ..., v_{r-1}` to a generic
     point and keeping `w = v₀` as variables in `Q = MvPolynomial (Fin (n + 1)) ℂ`, adjugate/Cramer
     produces a nonzero polynomial family `c : Mon n d → Q` in `ker MA_w`, while vanishing of all
     `(rA + 1)`-minors forces `ker MA_w = ker MB_w`. Formal differentiation via `MvPolynomial.pderiv`
     and induction on order `k ≥ m₀` then forces all Taylor coefficients of `c` of order `≤ d`
     (hence the top-degree coefficients of `c` itself) to vanish, contradicting `c ≠ 0`.
-/

open OMA.S_mo_40725 (VanishesTo InSystem)
open scoped Matrix

namespace OMA.S_mo_40725.ProofAux

private abbrev Mon (n d : ℕ) :=
  {β : Fin (n + 1) → Fin (d + 1) // ∑ i : Fin (n + 1), (β i).val = d}

private noncomputable def monToFinsupp {n d : ℕ} (β : Mon n d) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (β.1 i).val)

private lemma monToFinsupp_apply {n d : ℕ} (β : Mon n d) (i : Fin (n + 1)) :
    monToFinsupp β i = (β.1 i).val := rfl

private lemma monToFinsupp_injective {n d : ℕ} : Function.Injective (@monToFinsupp n d) := by
  intro β₁ β₂ h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i) h
  simpa only [monToFinsupp_apply] using hi

private lemma monToFinsupp_degree {n d : ℕ} (β : Mon n d) : (monToFinsupp β).degree = d := by
  rw [Finsupp.degree_apply]
  have hsum : ∑ i ∈ (monToFinsupp β).support, monToFinsupp β i =
      ∑ i : Fin (n + 1), monToFinsupp β i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    exact Finsupp.notMem_support_iff.mp hi
  rw [hsum]
  exact β.2

private def taylorCoeff {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin (n + 1) → R) (α β : Fin (n + 1) → ℕ) : R :=
  ∏ i : Fin (n + 1), ((Nat.choose (β i) (α i) : ℕ) : R) * (v i) ^ (β i - α i)

private lemma taylorCoeff_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (v : Fin (n + 1) → R) (α β : Fin (n + 1) → ℕ) :
    φ (taylorCoeff v α β) = taylorCoeff (fun i => φ (v i)) α β := by
  unfold taylorCoeff
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, map_natCast, map_pow]

private lemma taylorCoeff_eq_zero_of_lt {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin (n + 1) → R) (α β : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (h : β i < α i) :
    taylorCoeff v α β = 0 := by
  unfold taylorCoeff
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

private lemma taylorCoeff_same_degree {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin (n + 1) → R) (α β : Fin (n + 1) → ℕ) (hdeg : ∑ i, α i = ∑ i, β i) :
    taylorCoeff v α β = if α = β then 1 else 0 := by
  by_cases heq : α = β
  · subst heq
    rw [if_pos rfl]
    unfold taylorCoeff
    refine Finset.prod_eq_one fun i _ => ?_
    simp
  · rw [if_neg heq]
    have hex : ∃ i, β i < α i := by
      by_contra hall
      push Not at hall
      have hle : ∀ i, α i ≤ β i := hall
      have hge : ∀ i, β i ≤ α i := by
        intro i
        by_contra hlt
        push Not at hlt
        have hlt_sum : ∑ j : Fin (n + 1), α j < ∑ j : Fin (n + 1), β j :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      apply heq
      funext i
      exact le_antisymm (hle i) (hge i)
    rcases hex with ⟨i, hi⟩
    exact taylorCoeff_eq_zero_of_lt v α β i hi

private lemma coeff_monomial_single_mul {n : ℕ} (i : Fin (n + 1)) (k : ℕ) (c : ℂ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (α : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.coeff α (MvPolynomial.monomial (Finsupp.single i k) c * p) =
      if k ≤ α i then c * MvPolynomial.coeff (α - Finsupp.single i k) p else 0 := by
  rw [MvPolynomial.coeff_mul]
  by_cases hle : k ≤ α i
  · rw [if_pos hle]
    let x0 : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) :=
      (Finsupp.single i k, α - Finsupp.single i k)
    have hx0_add : x0.1 + x0.2 = α := by
      ext j
      simp only [x0, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; simp only [↓reduceIte]; omega
      · simp [hj]
    rw [Finset.sum_eq_single x0]
    · simp [x0, MvPolynomial.coeff_monomial]
    · intro x hx hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h1
      · exfalso
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        apply Prod.ext
        · exact h1.symm
        · ext j
          have hj := congrArg (fun f : Fin (n + 1) →₀ ℕ => f j) hx
          simp only [Finsupp.add_apply] at hj
          simp only [x0, Finsupp.tsub_apply, h1]
          omega
      · rw [zero_mul]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx0_add
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1
    · exfalso
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i) hx
      simp only [Finsupp.add_apply, ← h1, Finsupp.single_eq_same] at hi
      omega
    · rw [zero_mul]

private lemma coeff_prod_shift {n : ℕ} (v : Fin (n + 1) → ℂ) (β : Fin (n + 1) → ℕ)
    (s : Finset (Fin (n + 1))) :
    ∀ α : Fin (n + 1) →₀ ℕ,
      MvPolynomial.coeff α
          (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (v i) : MvPolynomial (Fin (n + 1)) ℂ) ^ β i) =
        if ∀ j, j ∉ s → α j = 0 then
          ∏ i ∈ s, ((Nat.choose (β i) (α i) : ℕ) : ℂ) * (v i) ^ (β i - α i)
        else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro α
    simp only [Finset.prod_empty, MvPolynomial.coeff_one, Finset.notMem_empty, not_false_eq_true,
      forall_const]
    by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) = α
    · subst h0
      simp
    · rw [if_neg h0]
      have hne : ¬ ∀ j : Fin (n + 1), α j = 0 := fun h => h0 (by ext j; exact (h j).symm)
      rw [if_neg hne]
  | @insert i s his ih =>
    intro α
    rw [Finset.prod_insert his]
    have hpow : (MvPolynomial.X i + MvPolynomial.C (v i) : MvPolynomial (Fin (n + 1)) ℂ) ^ β i =
        ∑ k ∈ Finset.range (β i + 1),
          MvPolynomial.monomial (Finsupp.single i k)
            (((Nat.choose (β i) k : ℕ) : ℂ) * (v i) ^ (β i - k)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_natCast, map_pow]
      ring
    rw [hpow, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (β i + 1),
        MvPolynomial.coeff α
          (MvPolynomial.monomial (Finsupp.single i k)
              (((Nat.choose (β i) k : ℕ) : ℂ) * (v i) ^ (β i - k)) *
            ∏ j ∈ s, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ β j) =
        if k = α i ∧ ∀ j, j ∉ insert i s → α j = 0 then
          (((Nat.choose (β i) k : ℕ) : ℂ) * (v i) ^ (β i - k)) *
            ∏ j ∈ s, ((Nat.choose (β j) (α j) : ℕ) : ℂ) * (v j) ^ (β j - α j)
        else 0 := by
      intro k _
      rw [coeff_monomial_single_mul]
      by_cases hk : k ≤ α i
      · rw [if_pos hk, ih (α - Finsupp.single i k)]
        have hcond : (∀ j, j ∉ s → (α - Finsupp.single i k) j = 0) ↔
            (k = α i ∧ ∀ j, j ∉ insert i s → α j = 0) := by
          constructor
          · intro h
            refine ⟨?_, fun j hj => ?_⟩
            · have hi0 := h i his
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hi0
              omega
            · have hj0 := h j (fun hjs => hj (Finset.mem_insert_of_mem hjs))
              have hji : i ≠ j := fun heq => hj (heq ▸ Finset.mem_insert_self i s)
              simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji.symm, tsub_zero] using hj0
          · rintro ⟨rfl, h⟩ j hjs
            by_cases hji : i = j
            · subst hji; simp
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hji), tsub_zero]
              exact h j (by simp [Finset.mem_insert, Ne.symm hji, hjs])
        split_ifs with h1 h2 h2
        · congr 1
          refine Finset.prod_congr rfl fun j hjs => ?_
          have hji : i ≠ j := fun heq => his (heq ▸ hjs)
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji.symm, tsub_zero]
        · exact absurd (hcond.mp h1) h2
        · exact absurd (hcond.mpr h2) h1
        · rw [mul_zero]
      · rw [if_neg hk, if_neg (fun h => hk h.1.le)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hout : ∀ j, j ∉ insert i s → α j = 0
    · rw [if_pos hout, Finset.prod_insert his]
      by_cases hle : α i ≤ β i
      · rw [Finset.sum_eq_single (α i)]
        · rw [if_pos ⟨rfl, hout⟩]
        · intro k _ hk
          rw [if_neg (fun h => hk h.1)]
        · intro hnot
          exfalso
          apply hnot
          exact Finset.mem_range.mpr (by omega)
      · have hzero : ∀ k ∈ Finset.range (β i + 1),
            (if k = α i ∧ ∀ j, j ∉ insert i s → α j = 0 then
              (((Nat.choose (β i) k : ℕ) : ℂ) * (v i) ^ (β i - k)) *
                ∏ j ∈ s, ((Nat.choose (β j) (α j) : ℕ) : ℂ) * (v j) ^ (β j - α j)
            else 0) = 0 := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [if_neg (fun h => by omega)]
        rw [Finset.sum_eq_zero hzero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
          zero_mul, zero_mul]
    · rw [if_neg hout]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg (fun h => hout h.2)]

private lemma coeff_bind₁_monomial {n d : ℕ} (v : Fin (n + 1) → ℂ) (β : Mon n d)
    (α : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.coeff α
        (MvPolynomial.bind₁ (fun i => (MvPolynomial.X i + MvPolynomial.C (v i) :
          MvPolynomial (Fin (n + 1)) ℂ)) (MvPolynomial.monomial (monToFinsupp β) (1 : ℂ))) =
      taylorCoeff v (fun i => α i) (fun i => (β.1 i).val) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  have hprod : ∏ i ∈ (monToFinsupp β).support,
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ monToFinsupp β i =
      ∏ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (β.1 i).val := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    have h0 : monToFinsupp β i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [h0, pow_zero]
  rw [hprod, map_prod]
  have hmap : ∀ i : Fin (n + 1),
      MvPolynomial.bind₁ (fun j => (MvPolynomial.X j + MvPolynomial.C (v j) :
        MvPolynomial (Fin (n + 1)) ℂ)) ((MvPolynomial.X i) ^ (β.1 i).val) =
      (MvPolynomial.X i + MvPolynomial.C (v i)) ^ (β.1 i).val := by
    intro i
    rw [map_pow, MvPolynomial.bind₁_X_right]
  simp_rw [hmap]
  have h := coeff_prod_shift v (fun i => (β.1 i).val) Finset.univ α
  simpa only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, forall_const, ↓reduceIte,
    taylorCoeff] using h

private lemma hom_as_vec {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous d) :
    f = ∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (MvPolynomial.coeff (monToFinsupp β) f) := by
  ext α
  rw [MvPolynomial.coeff_sum]
  by_cases hdeg : α.degree = d
  · have hle : ∀ i : Fin (n + 1), α i < d + 1 := by
      intro i
      have hsum : ∑ j : Fin (n + 1), α j = d := by
        rw [← hdeg, Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
          Finsupp.notMem_support_iff.mp hj).symm
      have hi : α i ≤ ∑ j : Fin (n + 1), α j :=
        Finset.single_le_sum (f := fun j : Fin (n + 1) => α j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    let β0 : Mon n d := ⟨fun i => ⟨α i, hle i⟩, by
      change ∑ i : Fin (n + 1), α i = d
      rw [← hdeg, Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
        Finsupp.notMem_support_iff.mp hj).symm⟩
    have hβ0 : monToFinsupp β0 = α := by ext i; rfl
    rw [Finset.sum_eq_single β0]
    · rw [MvPolynomial.coeff_monomial, if_pos hβ0, hβ0]
    · intro β _ hne
      rw [MvPolynomial.coeff_monomial, if_neg (fun heq => hne (monToFinsupp_injective (heq.trans hβ0.symm)))]
    · intro h; exact absurd (Finset.mem_univ β0) h
  · rw [hf.coeff_eq_zero hdeg]
    symm
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [MvPolynomial.coeff_monomial,
      if_neg (fun (heq : monToFinsupp β = α) => hdeg (heq ▸ monToFinsupp_degree β))]

private lemma coeff_bind₁_hom {n d : ℕ} (v : Fin (n + 1) → ℂ)
    (c : Mon n d → ℂ) (α : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.coeff α
        (MvPolynomial.bind₁ (fun i => (MvPolynomial.X i + MvPolynomial.C (v i) :
          MvPolynomial (Fin (n + 1)) ℂ))
          (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β))) =
      ∑ β : Mon n d, taylorCoeff v (fun i => α i) (fun i => (β.1 i).val) * c β := by
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hsmul : MvPolynomial.monomial (monToFinsupp β) (c β) =
      MvPolynomial.C (c β) * MvPolynomial.monomial (monToFinsupp β) (1 : ℂ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.coeff_C_mul,
    coeff_bind₁_monomial, mul_comm]

private lemma pderiv_taylorCoeff {n : ℕ} (i : Fin (n + 1)) (α β : Fin (n + 1) → ℕ) :
    MvPolynomial.pderiv i
        (taylorCoeff (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) α β) =
      ((α i + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
        taylorCoeff (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
          (Function.update α i (α i + 1)) β := by
  have hprod_other : ∀ s : Finset (Fin (n + 1)), i ∉ s →
      MvPolynomial.pderiv i
        (∏ j ∈ s, (((Nat.choose (β j) (α j) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
          MvPolynomial.X j ^ (β j - α j))) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert j s hjs ih =>
      intro hi
      have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hjs, MvPolynomial.pderiv_mul, ih his, mul_zero, add_zero]
      have hfac : MvPolynomial.pderiv i
          (((Nat.choose (β j) (α j) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
            MvPolynomial.X j ^ (β j - α j)) = 0 := by
        rw [← map_natCast MvPolynomial.C, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_X_of_ne hji, mul_zero, mul_zero]
      rw [hfac, zero_mul]
  unfold taylorCoeff
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), MvPolynomial.pderiv_mul,
    hprod_other _ (Finset.notMem_erase i Finset.univ), mul_zero, add_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : ∏ j ∈ Finset.univ.erase i,
        (((Nat.choose (β j) (Function.update α i (α i + 1) j) : ℕ) :
            MvPolynomial (Fin (n + 1)) ℂ) *
          MvPolynomial.X j ^ (β j - Function.update α i (α i + 1) j)) =
      ∏ j ∈ Finset.univ.erase i,
        (((Nat.choose (β j) (α j) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
          MvPolynomial.X j ^ (β j - α j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, Function.update_self, ← mul_assoc]
  congr 1
  rw [show ((Nat.choose (β i) (α i) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) =
      MvPolynomial.C ((Nat.choose (β i) (α i) : ℕ) : ℂ) from (map_natCast MvPolynomial.C _).symm,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    map_natCast]
  by_cases hle : β i ≤ α i
  · have hsub : β i - α i = 0 := by omega
    have hch : Nat.choose (β i) (α i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hsub, hch]
  · have hsub : β i - α i - 1 = β i - (α i + 1) := by omega
    have hch : Nat.choose (β i) (α i) * (β i - α i) = Nat.choose (β i) (α i + 1) * (α i + 1) :=
      (Nat.choose_succ_right_eq (β i) (α i)).symm
    have hcast : ((Nat.choose (β i) (α i) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
        ((β i - α i : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) =
      ((α i + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
        ((Nat.choose (β i) (α i + 1) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) := by
      exact_mod_cast (by linarith : Nat.choose (β i) (α i) * (β i - α i) =
        (α i + 1) * Nat.choose (β i) (α i + 1))
    rw [hsub]
    calc
      ((Nat.choose (β i) (α i) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
          (((β i - α i : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) * MvPolynomial.X i ^ (β i - (α i + 1)))
          = (((Nat.choose (β i) (α i) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
              ((β i - α i : ℕ) : MvPolynomial (Fin (n + 1)) ℂ)) *
              MvPolynomial.X i ^ (β i - (α i + 1)) := by ring
      _ = ((α i + 1 : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
            (((Nat.choose (β i) (α i + 1) : ℕ) : MvPolynomial (Fin (n + 1)) ℂ) *
              MvPolynomial.X i ^ (β i - (α i + 1))) := by rw [hcast]; ring

private lemma schur_row_span {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {k : ℕ} (M : Matrix I J ℂ) (rows : Fin k → I) (cols : Fin k → J)
    (hdet : (M.submatrix rows cols).det ≠ 0)
    (hzero : ∀ (r' : Fin (k + 1) → I) (c' : Fin (k + 1) → J), (M.submatrix r' c').det = 0)
    (i : I) :
    ∃ u : Fin k → ℂ, ∀ j : J, M i j = ∑ a : Fin k, u a * M (rows a) j := by
  let S : Matrix (Fin k) (Fin k) ℂ := M.submatrix rows cols
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  let r : Fin k → ℂ := fun a => M i (cols a)
  refine ⟨r ᵥ* S⁻¹, fun j => ?_⟩
  let b : Fin k → ℂ := fun a => M (rows a) j
  let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let B : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℂ :=
    Matrix.fromBlocks S (Matrix.of fun a _ => b a) (Matrix.of fun _ a => r a)
      (Matrix.of fun _ _ => M i j)
  have hB_eq : B = M.submatrix (Sum.elim rows (fun _ => i)) (Sum.elim cols (fun _ => j)) := by
    ext p q
    cases p <;> cases q <;> rfl
  have hB_det : B.det = 0 := by
    rw [← Matrix.det_reindex_self e B]
    have hre : Matrix.reindex e e B =
        M.submatrix (Sum.elim rows (fun _ => i) ∘ e.symm) (Sum.elim cols (fun _ => j) ∘ e.symm) := by
      rw [hB_eq]
      ext p q
      rfl
    rw [hre]
    exact hzero _ _
  let U : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.of fun a _ => -(S⁻¹ *ᵥ b) a)
      0 (1 : Matrix Unit Unit ℂ)
  have hU_det : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hBU : B * U =
      Matrix.fromBlocks S 0 (Matrix.of fun _ a => r a)
        (Matrix.of fun _ _ => M i j - r ⬝ᵥ (S⁻¹ *ᵥ b)) := by
    dsimp only [B, U]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext a _
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Matrix.zero_apply, mul_one,
        ↓reduceIte, Fintype.sum_unique]
      have hmv : ∑ c : Fin k, S a c * -(S⁻¹ *ᵥ b) c = -b a := by
        have h1 : ∑ c : Fin k, S a c * -(S⁻¹ *ᵥ b) c = -(S *ᵥ (S⁻¹ *ᵥ b)) a := by
          simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        rw [h1, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
      rw [hmv]
      ring
    · simp
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, mul_one]
      have hdot : ∑ c : Fin k, r c * -(S⁻¹ *ᵥ b) c = -(r ⬝ᵥ (S⁻¹ *ᵥ b)) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      rw [hdot]
      ring
  have hdet_prod : S.det * (M i j - r ⬝ᵥ (S⁻¹ *ᵥ b)) = 0 := by
    have h1 : (B * U).det = 0 := by rw [Matrix.det_mul, hB_det, zero_mul]
    rw [hBU, Matrix.det_fromBlocks_zero₁₂] at h1
    have hD_det : (Matrix.of fun (_ _ : Unit) => M i j - r ⬝ᵥ (S⁻¹ *ᵥ b)).det =
        M i j - r ⬝ᵥ (S⁻¹ *ᵥ b) := by
      simp
    rw [hD_det] at h1
    exact h1
  have hsub : M i j - r ⬝ᵥ (S⁻¹ *ᵥ b) = 0 := by
    rcases mul_eq_zero.mp hdet_prod with h | h
    · exact absurd h hdet
    · exact h
  have heq : M i j = (r ᵥ* S⁻¹) ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec] at hsub
    exact sub_eq_zero.mp hsub
  exact heq

private lemma eval_aeval_sub {r n : ℕ} (hr : 0 < r) (v0 : Fin r → Fin (n + 1) → ℂ)
    (w : Fin (n + 1) → ℂ) (q : MvPolynomial (Fin r × Fin (n + 1)) ℂ) :
    MvPolynomial.eval w
        (MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
          if p.1 = ⟨0, hr⟩ then (MvPolynomial.X p.2 : MvPolynomial (Fin (n + 1)) ℂ)
          else MvPolynomial.C (v0 p.1 p.2)) q) =
      MvPolynomial.eval (fun p : Fin r × Fin (n + 1) =>
        if p.1 = ⟨0, hr⟩ then w p.2 else v0 p.1 p.2) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    split_ifs <;> simp

end OMA.S_mo_40725.ProofAux

open OMA.S_mo_40725.ProofAux in
theorem OMA.solution : type_of% @OMA.S_mo_40725.main := by
  classical
  intro n r d _ hr m hm0
  let j0 : Fin r := ⟨0, hr⟩
  let m' : Fin r → ℤ := Function.update m j0 (m j0 + 1)
  let RowA := {p : Fin r × (Fin (n + 1) → Fin (d + 1)) // ((∑ i, (p.2 i).val : ℕ) : ℤ) < m p.1}
  let RowB := {p : Fin r × (Fin (n + 1) → Fin (d + 1)) // ((∑ i, (p.2 i).val : ℕ) : ℤ) < m' p.1}
  let liftRow : RowA → RowB := fun row =>
    ⟨row.1, by
      dsimp only [m']
      by_cases hj : row.1.1 = j0
      · have h2 := row.2
        rw [hj] at h2
        rw [hj, Function.update_self]
        linarith
      · rw [Function.update_of_ne hj]; exact row.2⟩
  let P := MvPolynomial (Fin r × Fin (n + 1)) ℂ
  let MA : Matrix RowA (Mon n d) P :=
    fun row β => taylorCoeff (fun i => MvPolynomial.X (row.1.1, i))
      (fun i => (row.1.2 i).val) (fun i => (β.1 i).val)
  let MB : Matrix RowB (Mon n d) P :=
    fun row β => taylorCoeff (fun i => MvPolynomial.X (row.1.1, i))
      (fun i => (row.1.2 i).val) (fun i => (β.1 i).val)
  let evalMatA (v : Fin r → Fin (n + 1) → ℂ) : Matrix RowA (Mon n d) ℂ :=
    MA.map (MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2))
  let evalMatB (v : Fin r → Fin (n + 1) → ℂ) : Matrix RowB (Mon n d) ℂ :=
    MB.map (MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2))
  have hevalA_entry : ∀ v row β, evalMatA v row β =
      taylorCoeff (v row.1.1) (fun i => (row.1.2 i).val) (fun i => (β.1 i).val) := by
    intro v row β
    change MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2) (MA row β) = _
    dsimp only [MA]
    rw [taylorCoeff_map]
    simp only [MvPolynomial.eval_X]
  have hevalB_entry : ∀ v row β, evalMatB v row β =
      taylorCoeff (v row.1.1) (fun i => (row.1.2 i).val) (fun i => (β.1 i).val) := by
    intro v row β
    change MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2) (MB row β) = _
    dsimp only [MB]
    rw [taylorCoeff_map]
    simp only [MvPolynomial.eval_X]
  have hvanish_iff : ∀ (v : Fin r → Fin (n + 1) → ℂ) (c : Mon n d → ℂ) (j : Fin r) (mj : ℤ),
      VanishesTo (v j) mj (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β)) ↔
        ∀ α : Fin (n + 1) → Fin (d + 1), ((∑ i, (α i).val : ℕ) : ℤ) < mj →
          ∑ β : Mon n d, taylorCoeff (v j) (fun i => (α i).val) (fun i => (β.1 i).val) * c β = 0 := by
    intro v c j mj
    constructor
    · intro h α hα
      let αf : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (α i).val)
      have hsum : (αf.sum fun _ e => e) = ∑ i, (α i).val := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rfl
      have h0 := h αf (by omega)
      rwa [coeff_bind₁_hom] at h0
    · intro h αf hαf
      rw [coeff_bind₁_hom]
      by_cases hlt : ∀ i, αf i < d + 1
      · let α : Fin (n + 1) → Fin (d + 1) := fun i => ⟨αf i, hlt i⟩
        have hsum : ∑ i, (α i).val = (αf.sum fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact h α (by omega)
      · push Not at hlt
        rcases hlt with ⟨i, hi⟩
        refine Finset.sum_eq_zero fun β _ => ?_
        have hlt_β : (β.1 i).val < αf i := lt_of_lt_of_le (β.1 i).isLt hi
        rw [taylorCoeff_eq_zero_of_lt _ _ _ i hlt_β, zero_mul]
  have hkerA_iff : ∀ (v : Fin r → Fin (n + 1) → ℂ) (c : Mon n d → ℂ),
      InSystem d m v (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β)) ↔
        evalMatA v *ᵥ c = 0 := by
    intro v c
    have hhom : (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β)).IsHomogeneous d := by
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      refine Submodule.sum_mem _ fun β _ => ?_
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial (c β) (monToFinsupp_degree β)
    constructor
    · intro ⟨_, hvan⟩
      funext row
      change ∑ β : Mon n d, evalMatA v row β * c β = 0
      simp_rw [hevalA_entry]
      exact (hvanish_iff v c row.1.1 (m row.1.1)).mp (hvan row.1.1) row.1.2 row.2
    · intro hmv
      refine ⟨hhom, fun j => (hvanish_iff v c j (m j)).mpr fun α hα => ?_⟩
      have h0 := congr_fun hmv ⟨(j, α), hα⟩
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, hevalA_entry] using h0
  have hkerB_iff : ∀ (v : Fin r → Fin (n + 1) → ℂ) (c : Mon n d → ℂ),
      (InSystem d m v (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β)) ∧
        VanishesTo (v j0) (m j0 + 1)
          (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β))) ↔
        evalMatB v *ᵥ c = 0 := by
    intro v c
    have hhom : (∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β)).IsHomogeneous d := by
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      refine Submodule.sum_mem _ fun β _ => ?_
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial (c β) (monToFinsupp_degree β)
    constructor
    · intro ⟨⟨_, hvan⟩, hvan0⟩
      funext row
      change ∑ β : Mon n d, evalMatB v row β * c β = 0
      simp_rw [hevalB_entry]
      by_cases hj : row.1.1 = j0
      · have hlt : ((∑ i, (row.1.2 i).val : ℕ) : ℤ) < m j0 + 1 := by
          have := row.2
          dsimp only [m'] at this
          rw [hj, Function.update_self] at this
          exact this
        rw [hj]
        exact (hvanish_iff v c j0 (m j0 + 1)).mp hvan0 row.1.2 hlt
      · have hlt : ((∑ i, (row.1.2 i).val : ℕ) : ℤ) < m row.1.1 := by
          have := row.2
          dsimp only [m'] at this
          rw [Function.update_of_ne hj] at this
          exact this
        exact (hvanish_iff v c row.1.1 (m row.1.1)).mp (hvan row.1.1) row.1.2 hlt
    · intro hmv
      refine ⟨⟨hhom, fun j => (hvanish_iff v c j (m j)).mpr fun α hα => ?_⟩,
        (hvanish_iff v c j0 (m j0 + 1)).mpr fun α hα => ?_⟩
      · have hlt' : ((∑ i, (α i).val : ℕ) : ℤ) < m' j := by
          dsimp only [m']
          by_cases hj : j = j0
          · rw [hj, Function.update_self]; rw [hj] at hα; linarith
          · rw [Function.update_of_ne hj]; exact hα
        have h0 := congr_fun hmv ⟨(j, α), hlt'⟩
        simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, hevalB_entry] using h0
      · have hlt' : ((∑ i, (α i).val : ℕ) : ℤ) < m' j0 := by
          dsimp only [m']; rw [Function.update_self]; exact hα
        have h0 := congr_fun hmv ⟨(j0, α), hlt'⟩
        simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, hevalB_entry] using h0
  let N : ℕ := Fintype.card (Mon n d)
  let HasMinorA (k : ℕ) : Prop :=
    ∃ (rows : Fin k → RowA) (cols : Fin k → Mon n d), (MA.submatrix rows cols).det ≠ 0
  let HasMinorB (k : ℕ) : Prop :=
    ∃ (rows : Fin k → RowB) (cols : Fin k → Mon n d), (MB.submatrix rows cols).det ≠ 0
  have hminor_le : ∀ {I : Type} (M : Matrix I (Mon n d) P) (k : ℕ)
      (rows : Fin k → I) (cols : Fin k → Mon n d),
      (M.submatrix rows cols).det ≠ 0 → k ≤ N := by
    intro I M k rows cols hdet
    have hinj : Function.Injective cols := by
      intro a b hab
      by_contra hne
      apply hdet
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hab])
    have := Fintype.card_le_of_injective cols hinj
    simpa only [Fintype.card_fin] using this
  let SA : Finset ℕ := (Finset.range (N + 1)).filter HasMinorA
  let SB : Finset ℕ := (Finset.range (N + 1)).filter HasMinorB
  have h0A : 0 ∈ SA := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ N, Fin.elim0, Fin.elim0, by simp⟩
  have h0B : 0 ∈ SB := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ N, Fin.elim0, Fin.elim0, by simp⟩
  let rA : ℕ := SA.max' ⟨0, h0A⟩
  let rB : ℕ := SB.max' ⟨0, h0B⟩
  have hrA_mem : rA ∈ SA := Finset.max'_mem SA ⟨0, h0A⟩
  have hrB_mem : rB ∈ SB := Finset.max'_mem SB ⟨0, h0B⟩
  have hrA_le_N : rA ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrA_mem).1)
  have hrA_has : HasMinorA rA := (Finset.mem_filter.mp hrA_mem).2
  have hrB_has : HasMinorB rB := (Finset.mem_filter.mp hrB_mem).2
  have hrA_le_rB : rA ≤ rB := by
    rcases hrA_has with ⟨rowsA, colsA, hdetA⟩
    have hmem : rA ∈ SB := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), liftRow ∘ rowsA, colsA, ?_⟩
      have hsub : MB.submatrix (liftRow ∘ rowsA) colsA = MA.submatrix rowsA colsA := by
        ext a b; rfl
      rw [hsub]
      exact hdetA
    exact Finset.le_max' SB rA hmem
  by_cases hcase1 : rA = N
  · rcases hrA_has with ⟨rowsA, colsA, hdetA⟩
    refine ⟨(MA.submatrix rowsA colsA).det, hdetA, fun v _ hFv ⟨f, hf_in, hf_ne⟩ => ?_⟩
    exfalso
    let c : Mon n d → ℂ := fun β => MvPolynomial.coeff (monToFinsupp β) f
    have hf_eq : f = ∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β) := hom_as_vec hf_in.1
    rw [hf_eq] at hf_in hf_ne
    have hmv : evalMatA v *ᵥ c = 0 := (hkerA_iff v c).mp hf_in
    have hdet_v : ((evalMatA v).submatrix rowsA colsA).det ≠ 0 := by
      have hmap : ((evalMatA v).submatrix rowsA colsA).det =
          MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2)
            (MA.submatrix rowsA colsA).det := by
        rw [RingHom.map_det]
        rfl
      rw [hmap]
      exact hFv
    have hcols_inj : Function.Injective colsA := by
      intro a b hab
      by_contra hne
      apply hdet_v
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hab])
    have hcols_bij : Function.Bijective colsA :=
      (Fintype.bijective_iff_injective_and_card colsA).mpr ⟨hcols_inj, by rw [Fintype.card_fin, hcase1]⟩
    have hsub_mv : ((evalMatA v).submatrix rowsA colsA) *ᵥ (c ∘ colsA) = 0 := by
      funext a
      have hrow := congr_fun hmv (rowsA a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.submatrix_apply, Function.comp_apply] at hrow ⊢
      have heq := Fintype.sum_equiv (Equiv.ofBijective colsA hcols_bij)
        (fun a' => evalMatA v (rowsA a) (colsA a') * c (colsA a'))
        (fun β => evalMatA v (rowsA a) β * c β) (fun _ => rfl)
      rw [heq, hrow]
    have hcc : c ∘ colsA = 0 := by
      have hinv := Matrix.nonsing_inv_mul ((evalMatA v).submatrix rowsA colsA)
        (isUnit_iff_ne_zero.mpr hdet_v)
      calc
        c ∘ colsA = (((evalMatA v).submatrix rowsA colsA)⁻¹ *
            ((evalMatA v).submatrix rowsA colsA)) *ᵥ (c ∘ colsA) := by
              rw [hinv, Matrix.one_mulVec]
        _ = ((evalMatA v).submatrix rowsA colsA)⁻¹ *ᵥ
            (((evalMatA v).submatrix rowsA colsA) *ᵥ (c ∘ colsA)) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub_mv, Matrix.mulVec_zero]
    have hc0 : c = 0 := by
      funext β
      obtain ⟨a, rfl⟩ := hcols_bij.2 β
      exact congr_fun hcc a
    apply hf_ne
    simp [hc0]
  · by_cases hcase2 : rA < rB
    · rcases hrB_has with ⟨rowsB, colsB, hdetB⟩
      refine ⟨(MB.submatrix rowsB colsB).det, hdetB, fun v _ hFv _ => ?_⟩
      have hdetB_v : ((evalMatB v).submatrix rowsB colsB).det ≠ 0 := by
        have hmap : ((evalMatB v).submatrix rowsB colsB).det =
            MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2)
              (MB.submatrix rowsB colsB).det := by
          rw [RingHom.map_det]
          rfl
        rw [hmap]
        exact hFv
      let HasV (k : ℕ) : Prop :=
        ∃ (rows' : Fin k → RowA) (cols' : Fin k → Mon n d),
          ((evalMatA v).submatrix rows' cols').det ≠ 0
      let SV : Finset ℕ := (Finset.range (N + 1)).filter HasV
      have h0V : 0 ∈ SV := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.zero_lt_succ N, Fin.elim0, Fin.elim0, by simp⟩
      let k : ℕ := SV.max' ⟨0, h0V⟩
      have hk_mem : k ∈ SV := Finset.max'_mem SV ⟨0, h0V⟩
      obtain ⟨rowsV, colsV, hdetV⟩ := (Finset.mem_filter.mp hk_mem).2
      have hdetV_poly : ∀ {m' : ℕ} (rows' : Fin m' → RowA) (cols' : Fin m' → Mon n d),
          ((evalMatA v).submatrix rows' cols').det ≠ 0 → (MA.submatrix rows' cols').det ≠ 0 := by
        intro m' rows' cols' hne h0
        apply hne
        have hmap : ((evalMatA v).submatrix rows' cols').det =
            MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2)
              (MA.submatrix rows' cols').det := by
          rw [RingHom.map_det]
          rfl
        rw [hmap, h0, map_zero]
      have hk_le : k ≤ rA := by
        have hpoly := hdetV_poly rowsV colsV hdetV
        have hltN : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
        exact Finset.le_max' SA k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, rowsV, colsV, hpoly⟩)
      have hk_lt : k < rB := lt_of_le_of_lt hk_le hcase2
      have hk_max : ∀ (rows' : Fin (k + 1) → RowA) (cols' : Fin (k + 1) → Mon n d),
          ((evalMatA v).submatrix rows' cols').det = 0 := by
        intro rows' cols'
        by_contra hne
        have hinj' : Function.Injective cols' := by
          intro a b hab
          by_contra hne_ab
          apply hne
          exact Matrix.det_zero_of_column_eq hne_ab (fun i => by simp [Matrix.submatrix_apply, hab])
        have hleN : k + 1 ≤ N := by
          have := Fintype.card_le_of_injective cols' hinj'
          simpa only [Fintype.card_fin] using this
        have hmem : k + 1 ∈ SV :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rows', cols', hne⟩
        have := Finset.le_max' SV (k + 1) hmem
        omega
      let L : (Fin rB → ℂ) →ₗ[ℂ] (Fin k → ℂ) := ((evalMatA v).submatrix rowsV colsB).mulVecLin
      have hnot_inj : ¬ Function.Injective L := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_fintype_fun_eq_card ℂ, Module.finrank_fintype_fun_eq_card ℂ,
          Fintype.card_fin, Fintype.card_fin] at hle
        omega
      obtain ⟨u1, u2, hLu, hune⟩ := Function.not_injective_iff.mp hnot_inj
      let u : Fin rB → ℂ := u1 - u2
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hune
      have hLu0 : ((evalMatA v).submatrix rowsV colsB) *ᵥ u = 0 := by
        change L (u1 - u2) = 0
        rw [map_sub, hLu, sub_self]
      have hcolsB_inj : Function.Injective colsB := by
        intro a b hab
        by_contra hne
        apply hdetB_v
        exact Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hab])
      let c : Mon n d → ℂ := fun β => ∑ b : Fin rB, if colsB b = β then u b else 0
      have hmv_any : ∀ {I : Type} (M : Matrix I (Mon n d) ℂ) (row : I),
          (M *ᵥ c) row = ∑ b : Fin rB, M row (colsB b) * u b := by
        intro I M row
        simp only [Matrix.mulVec, dotProduct, c, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (colsB b)]
        · simp
        · intro β _ hne
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ (colsB b)) h
      have hmvA : evalMatA v *ᵥ c = 0 := by
        funext row
        obtain ⟨coeff, hcoeff⟩ := schur_row_span (evalMatA v) rowsV colsV hdetV hk_max row
        change ∑ β : Mon n d, evalMatA v row β * c β = 0
        simp_rw [hcoeff, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hfac : ∑ β : Mon n d, coeff a * evalMatA v (rowsV a) β * c β =
            coeff a * ((evalMatA v *ᵥ c) (rowsV a)) := by
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hfac, hmv_any (evalMatA v) (rowsV a)]
        have ha := congr_fun hLu0 a
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at ha
        rw [ha, mul_zero]
      have hmvB_ne : evalMatB v *ᵥ c ≠ 0 := by
        intro hB0
        have hsub : ((evalMatB v).submatrix rowsB colsB) *ᵥ u = 0 := by
          funext a
          have ha := congr_fun hB0 (rowsB a)
          rw [hmv_any (evalMatB v) (rowsB a)] at ha
          exact ha
        have hu0 : u = 0 := by
          have hinv := Matrix.nonsing_inv_mul ((evalMatB v).submatrix rowsB colsB)
            (isUnit_iff_ne_zero.mpr hdetB_v)
          calc
            u = (((evalMatB v).submatrix rowsB colsB)⁻¹ *
                ((evalMatB v).submatrix rowsB colsB)) *ᵥ u := by rw [hinv, Matrix.one_mulVec]
            _ = ((evalMatB v).submatrix rowsB colsB)⁻¹ *ᵥ
                (((evalMatB v).submatrix rowsB colsB) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hsub, Matrix.mulVec_zero]
        exact hu_ne hu0
      let f : MvPolynomial (Fin (n + 1)) ℂ :=
        ∑ β : Mon n d, MvPolynomial.monomial (monToFinsupp β) (c β)
      refine ⟨f, (hkerA_iff v c).mpr hmvA, fun hvan0 => hmvB_ne ((hkerB_iff v c).mp ⟨(hkerA_iff v c).mpr hmvA, hvan0⟩)⟩
    · exfalso
      have hrAB : rA = rB := le_antisymm hrA_le_rB (by omega)
      have hrA_lt_N : rA < N := lt_of_le_of_ne hrA_le_N hcase1
      rcases hrA_has with ⟨rowsA, colsA, hdetA⟩
      have hex_v0 : ∃ v0 : Fin r × Fin (n + 1) → ℂ,
          MvPolynomial.eval v0 (MA.submatrix rowsA colsA).det ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hdetA
        exact MvPolynomial.funext fun x => by rw [hall x, map_zero]
      rcases hex_v0 with ⟨v0_pair, hv0_ne⟩
      let v0 : Fin r → Fin (n + 1) → ℂ := fun j i => v0_pair (j, i)
      let Q := MvPolynomial (Fin (n + 1)) ℂ
      let φ : P →+* Q :=
        (MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
          if p.1 = j0 then (MvPolynomial.X p.2 : Q) else MvPolynomial.C (v0 p.1 p.2))).toRingHom
      let MAw : Matrix RowA (Mon n d) Q := MA.map φ
      let MBw : Matrix RowB (Mon n d) Q := MB.map φ
      let S : Matrix (Fin rA) (Fin rA) Q := MAw.submatrix rowsA colsA
      let Δw : Q := S.det
      have hΔw_eq : Δw = φ (MA.submatrix rowsA colsA).det := by
        dsimp only [Δw, S, MAw]
        rw [RingHom.map_det]
        rfl
      have hΔw_ne : Δw ≠ 0 := by
        intro h0
        apply hv0_ne
        have hev := congrArg (MvPolynomial.eval (v0 j0)) h0
        rw [hΔw_eq, map_zero] at hev
        have hsub := eval_aeval_sub hr v0 (v0 j0) (MA.submatrix rowsA colsA).det
        have hfun : (fun p : Fin r × Fin (n + 1) => if p.1 = j0 then v0 j0 p.2 else v0 p.1 p.2) = v0_pair := by
          funext ⟨j, i⟩
          by_cases hj : j = j0
          · subst hj; simp [v0]
          · simp [hj, v0]
        rw [hfun] at hsub
        exact hsub.symm.trans hev
      have hcolsA_inj : Function.Injective colsA := by
        intro a b hab
        by_contra hne
        apply hdetA
        exact Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hab])
      have hex_β0 : ∃ β0 : Mon n d, β0 ∉ Set.range colsA := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective colsA := fun β => by
          have := hall β
          simpa using this
        have hle := Fintype.card_le_of_surjective colsA hsurj
        rw [Fintype.card_fin] at hle
        omega
      rcases hex_β0 with ⟨β0, hβ0_not⟩
      let b : Fin rA → Q := fun a => MAw (rowsA a) β0
      let sol : Fin rA → Q := S.adjugate *ᵥ b
      let c : Mon n d → Q := fun β =>
        if β = β0 then Δw
        else if h : ∃ a : Fin rA, colsA a = β then -sol (Classical.choose h)
        else 0
      have hc_β0 : c β0 = Δw := by simp [c]
      have hc_cols : ∀ a : Fin rA, c (colsA a) = -sol a := by
        intro a
        have hne : colsA a ≠ β0 := fun heq => hβ0_not ⟨a, heq⟩
        have hex : ∃ a' : Fin rA, colsA a' = colsA a := ⟨a, rfl⟩
        have hch : Classical.choose hex = a := hcolsA_inj (Classical.choose_spec hex)
        simp only [c, hne, ↓reduceDIte, ↓reduceIte, hex, hch]
      have hc_rows : ∀ a : Fin rA, (MAw *ᵥ c) (rowsA a) = 0 := by
        intro a
        change ∑ β : Mon n d, MAw (rowsA a) β * c β = 0
        let Tset : Finset (Mon n d) := insert β0 (Finset.univ.image colsA)
        have hsupp : ∑ β : Mon n d, MAw (rowsA a) β * c β = ∑ β ∈ Tset, MAw (rowsA a) β * c β := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot => ?_
          have h1 : β ≠ β0 := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
          have h2 : ¬ ∃ a' : Fin rA, colsA a' = β := by
            rintro ⟨a', rfl⟩
            exact hnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem colsA (Finset.mem_univ a')))
          simp [c, h1, h2]
        rw [hsupp]
        have hβ0_not_img : β0 ∉ Finset.univ.image colsA := by
          rw [Finset.mem_image]
          rintro ⟨a', _, heq⟩
          exact hβ0_not ⟨a', heq⟩
        rw [Finset.sum_insert hβ0_not_img, Finset.sum_image (fun x _ y _ hxy => hcolsA_inj hxy),
          hc_β0]
        simp_rw [hc_cols]
        have hSsol : ∑ a' : Fin rA, MAw (rowsA a) (colsA a') * (-sol a') = -(Δw * b a) := by
          have h1 : ∑ a' : Fin rA, MAw (rowsA a) (colsA a') * (-sol a') = -(S *ᵥ sol) a := by
            calc ∑ a' : Fin rA, MAw (rowsA a) (colsA a') * (-sol a')
                = ∑ a' : Fin rA, -(MAw (rowsA a) (colsA a') * sol a') :=
                  Finset.sum_congr rfl fun a' _ => mul_neg _ _
              _ = -(∑ a' : Fin rA, MAw (rowsA a) (colsA a') * sol a') := by
                  simp only [Finset.sum_neg_distrib]
              _ = -(S *ᵥ sol) a := rfl
          rw [h1]
          dsimp only [sol]
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul]
        rw [hSsol]
        change b a * Δw + -(Δw * b a) = 0
        ring
      have hrow_imp : ∀ (g : Mon n d → Q), (∀ a : Fin rA, (MAw *ᵥ g) (rowsA a) = 0) →
          MBw *ᵥ g = 0 := by
        intro g hg
        funext row
        have hmul0 : (MBw *ᵥ g) row * Δw = 0 := by
          apply MvPolynomial.funext
          intro w
          rw [map_mul, map_zero]
          by_cases hΔ : MvPolynomial.eval w Δw = 0
          · rw [hΔ, mul_zero]
          · let vw : Fin r → Fin (n + 1) → ℂ := fun j i => if j = j0 then w i else v0 j i
            have hev_M : ∀ (row' : RowB) (β : Mon n d),
                MvPolynomial.eval w (MBw row' β) = evalMatB vw row' β := by
              intro row' β
              change MvPolynomial.eval w
                (MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
                  if p.1 = ⟨0, hr⟩ then (MvPolynomial.X p.2 : Q) else MvPolynomial.C (v0 p.1 p.2))
                  (MB row' β)) = _
              rw [eval_aeval_sub hr v0 w (MB row' β)]
              rfl
            have hev_A : ∀ (row' : RowA) (β : Mon n d),
                MvPolynomial.eval w (MAw row' β) = evalMatB vw (liftRow row') β := by
              intro row' β
              change MvPolynomial.eval w
                (MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
                  if p.1 = ⟨0, hr⟩ then (MvPolynomial.X p.2 : Q) else MvPolynomial.C (v0 p.1 p.2))
                  (MA row' β)) = _
              rw [eval_aeval_sub hr v0 w (MA row' β)]
              rfl
            have hS_det_w : ((evalMatB vw).submatrix (liftRow ∘ rowsA) colsA).det ≠ 0 := by
              have hmap : ((evalMatB vw).submatrix (liftRow ∘ rowsA) colsA).det =
                  MvPolynomial.eval w Δw := by
                dsimp only [Δw]
                rw [RingHom.map_det]
                congr 1
                ext a b'
                exact (hev_A (rowsA a) (colsA b')).symm
              rw [hmap]
              exact hΔ
            have hzeroB_w : ∀ (r' : Fin (rA + 1) → RowB) (c' : Fin (rA + 1) → Mon n d),
                ((evalMatB vw).submatrix r' c').det = 0 := by
              intro r' c'
              have hzero_poly : (MB.submatrix r' c').det = 0 := by
                by_contra hne
                have hleN := hminor_le MB (rA + 1) r' c' hne
                have hmem : rA + 1 ∈ SB :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), r', c', hne⟩
                have := Finset.le_max' SB (rA + 1) hmem
                omega
              have hmap : ((evalMatB vw).submatrix r' c').det =
                  MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => vw p.1 p.2)
                    (MB.submatrix r' c').det := by
                rw [RingHom.map_det]
                rfl
              rw [hmap, hzero_poly, map_zero]
            obtain ⟨u, hu⟩ := schur_row_span (evalMatB vw) (liftRow ∘ rowsA) colsA hS_det_w hzeroB_w row
            have hrow_zero : MvPolynomial.eval w ((MBw *ᵥ g) row) = 0 := by
              change MvPolynomial.eval w (∑ β : Mon n d, MBw row β * g β) = 0
              rw [map_sum]
              simp_rw [map_mul, hev_M, hu, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun a _ => ?_
              have hga := congrArg (MvPolynomial.eval w) (hg a)
              change MvPolynomial.eval w (∑ β : Mon n d, MAw (rowsA a) β * g β) = 0 at hga
              rw [map_sum] at hga
              simp_rw [map_mul, hev_A] at hga
              calc
                ∑ β : Mon n d, u a * evalMatB vw (liftRow (rowsA a)) β * MvPolynomial.eval w (g β)
                    = u a * ∑ β : Mon n d, evalMatB vw (liftRow (rowsA a)) β * MvPolynomial.eval w (g β) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun β _ => by ring
                _ = 0 := by rw [hga, mul_zero]
            rw [hrow_zero, zero_mul]
        rcases mul_eq_zero.mp hmul0 with h0 | hΔ0
        · exact h0
        · exact absurd hΔ0 hΔw_ne
      have hMAw_entry0 : ∀ (row : RowA) (β : Mon n d), row.1.1 = j0 →
          MAw row β = taylorCoeff MvPolynomial.X (fun i => (row.1.2 i).val) (fun i => (β.1 i).val) := by
        intro row β hj
        change φ (MA row β) = _
        dsimp only [MA]
        rw [taylorCoeff_map]
        have hv : (fun i => φ (MvPolynomial.X (row.1.1, i))) = MvPolynomial.X := by
          funext i
          change MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
            if p.1 = j0 then (MvPolynomial.X p.2 : Q) else MvPolynomial.C (v0 p.1 p.2))
            (MvPolynomial.X (row.1.1, i)) = MvPolynomial.X i
          rw [MvPolynomial.aeval_X, if_pos hj]
        rw [hv]
      have hMBw_entry0 : ∀ (row : RowB) (β : Mon n d), row.1.1 = j0 →
          MBw row β = taylorCoeff MvPolynomial.X (fun i => (row.1.2 i).val) (fun i => (β.1 i).val) := by
        intro row β hj
        change φ (MB row β) = _
        dsimp only [MB]
        rw [taylorCoeff_map]
        have hv : (fun i => φ (MvPolynomial.X (row.1.1, i))) = MvPolynomial.X := by
          funext i
          change MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
            if p.1 = j0 then (MvPolynomial.X p.2 : Q) else MvPolynomial.C (v0 p.1 p.2))
            (MvPolynomial.X (row.1.1, i)) = MvPolynomial.X i
          rw [MvPolynomial.aeval_X, if_pos hj]
        rw [hv]
      have hMAw_entry_ne : ∀ (row : RowA) (β : Mon n d), row.1.1 ≠ j0 →
          MAw row β = MvPolynomial.C (taylorCoeff (v0 row.1.1) (fun i => (row.1.2 i).val) (fun i => (β.1 i).val)) := by
        intro row β hj
        change φ (MA row β) = _
        dsimp only [MA]
        rw [taylorCoeff_map, taylorCoeff_map]
        have hv : (fun i => φ (MvPolynomial.X (row.1.1, i))) = fun i => MvPolynomial.C (v0 row.1.1 i) := by
          funext i
          change MvPolynomial.aeval (fun p : Fin r × Fin (n + 1) =>
            if p.1 = j0 then (MvPolynomial.X p.2 : Q) else MvPolynomial.C (v0 p.1 p.2))
            (MvPolynomial.X (row.1.1, i)) = MvPolynomial.C (v0 row.1.1 i)
          rw [MvPolynomial.aeval_X, if_neg hj]
        rw [hv]
      have hMAw_ker : ∀ g : Mon n d → Q, (∀ a : Fin rA, (MAw *ᵥ g) (rowsA a) = 0) →
          MAw *ᵥ g = 0 := by
        intro g hg
        have hB := hrow_imp g hg
        funext row
        have h0 := congr_fun hB (liftRow row)
        exact h0
      have hind : ∀ (k : ℕ) (g : Mon n d → Q), MAw *ᵥ g = 0 →
          ∀ α : Fin (n + 1) → ℕ, ((∑ i, α i : ℕ) : ℤ) ≤ m j0 + (k : ℤ) →
            ∑ β : Mon n d, g β *
              taylorCoeff (MvPolynomial.X : Fin (n + 1) → Q) α (fun i => (β.1 i).val) = 0 := by
        intro k
        induction k with
        | zero =>
          intro g hg α hα
          by_cases hlt : ∀ i, α i < d + 1
          · let α' : Fin (n + 1) → Fin (d + 1) := fun i => ⟨α i, hlt i⟩
            have hlt' : ((∑ i, (α' i).val : ℕ) : ℤ) < m' j0 := by
              dsimp only [m', α']
              rw [Function.update_self]
              omega
            have hB := congr_fun (hrow_imp g fun a => congr_fun hg (rowsA a)) ⟨(j0, α'), hlt'⟩
            change ∑ β : Mon n d, MBw ⟨(j0, α'), hlt'⟩ β * g β = 0 at hB
            have heq : ∑ β : Mon n d, g β * taylorCoeff MvPolynomial.X α (fun i => (β.1 i).val) =
                ∑ β : Mon n d, MBw ⟨(j0, α'), hlt'⟩ β * g β := by
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [hMBw_entry0 ⟨(j0, α'), hlt'⟩ β rfl, mul_comm]
            rw [heq, hB]
          · push Not at hlt
            rcases hlt with ⟨i, hi⟩
            refine Finset.sum_eq_zero fun β _ => ?_
            rw [taylorCoeff_eq_zero_of_lt _ _ _ i (lt_of_lt_of_le (β.1 i).isLt hi), mul_zero]
        | succ k ih =>
          intro g hg α hα
          have hmj0 : 0 ≤ m j0 := hm0
          by_cases hle : ((∑ i, α i : ℕ) : ℤ) ≤ m j0 + (k : ℤ)
          · exact ih g hg α hle
          · have hpos : 0 < ∑ i, α i := by omega
            have hex_i : ∃ i : Fin (n + 1), 0 < α i := by
              by_contra hall
              push Not at hall
              have h0 : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
              omega
            rcases hex_i with ⟨i0, hi0⟩
            let α' : Fin (n + 1) → ℕ := Function.update α i0 (α i0 - 1)
            have hα_upd : Function.update α' i0 (α' i0 + 1) = α := by
              funext j
              by_cases hj : j = i0
              · subst hj; simp [α']; omega
              · simp [α', hj]
            have hsum_α' : ∑ i, α' i + 1 = ∑ i, α i := by
              rw [← Finset.add_sum_erase Finset.univ α' (Finset.mem_univ i0),
                ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i0)]
              have her : ∑ j ∈ Finset.univ.erase i0, α' j = ∑ j ∈ Finset.univ.erase i0, α j :=
                Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [her]
              simp only [α', Function.update_self]
              omega
            have hα'_le : ((∑ i, α' i : ℕ) : ℤ) ≤ m j0 + (k : ℤ) := by omega
            have hdg_ker : MAw *ᵥ (fun β => MvPolynomial.pderiv i0 (g β)) = 0 := by
              funext row
              change ∑ β : Mon n d, MAw row β * MvPolynomial.pderiv i0 (g β) = 0
              by_cases hj : row.1.1 = j0
              · have hγ_lt : ((∑ i, (row.1.2 i).val : ℕ) : ℤ) < m j0 := by
                  have := row.2; rwa [hj] at this
                let γ : Fin (n + 1) → ℕ := fun i => (row.1.2 i).val
                have hγ_lt' : ((∑ i, γ i : ℕ) : ℤ) < m j0 := hγ_lt
                have hγ0 : ∑ β : Mon n d, g β * taylorCoeff MvPolynomial.X γ (fun i => (β.1 i).val) = 0 :=
                  ih g hg γ (by omega)
                have hγ_upd_sum : ∑ i, Function.update γ i0 (γ i0 + 1) i = ∑ i, γ i + 1 := by
                  rw [← Finset.add_sum_erase Finset.univ (Function.update γ i0 (γ i0 + 1)) (Finset.mem_univ i0),
                    ← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ i0)]
                  have her : ∑ j ∈ Finset.univ.erase i0, Function.update γ i0 (γ i0 + 1) j =
                      ∑ j ∈ Finset.univ.erase i0, γ j :=
                    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
                  rw [her, Function.update_self]
                  omega
                have hγ1 : ∑ β : Mon n d, g β *
                    taylorCoeff MvPolynomial.X (Function.update γ i0 (γ i0 + 1)) (fun i => (β.1 i).val) = 0 :=
                  ih g hg (Function.update γ i0 (γ i0 + 1)) (by omega)
                have hder := congrArg (MvPolynomial.pderiv i0) hγ0
                rw [map_sum, map_zero] at hder
                have hexp : ∑ β : Mon n d, MvPolynomial.pderiv i0
                      (g β * taylorCoeff MvPolynomial.X γ (fun i => (β.1 i).val)) =
                    (∑ β : Mon n d, MAw row β * MvPolynomial.pderiv i0 (g β)) +
                    ((γ i0 + 1 : ℕ) : Q) *
                      ∑ β : Mon n d, g β *
                        taylorCoeff MvPolynomial.X (Function.update γ i0 (γ i0 + 1)) (fun i => (β.1 i).val) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun β _ => ?_
                  rw [MvPolynomial.pderiv_mul, pderiv_taylorCoeff, hMAw_entry0 row β hj]
                  dsimp only [γ]
                  ring
                rw [hexp, hγ1, mul_zero, add_zero] at hder
                exact hder
              · have hrow0 := congr_fun hg row
                change ∑ β : Mon n d, MAw row β * g β = 0 at hrow0
                have hder := congrArg (MvPolynomial.pderiv i0) hrow0
                rw [map_sum, map_zero] at hder
                refine Eq.trans ?_ hder
                refine Finset.sum_congr rfl fun β _ => ?_
                rw [hMAw_entry_ne row β hj, MvPolynomial.pderiv_C_mul]
            have hstep1 : ∑ β : Mon n d, g β *
                taylorCoeff MvPolynomial.X α' (fun i => (β.1 i).val) = 0 := ih g hg α' hα'_le
            have hstep2 : ∑ β : Mon n d, MvPolynomial.pderiv i0 (g β) *
                taylorCoeff MvPolynomial.X α' (fun i => (β.1 i).val) = 0 :=
              ih (fun β => MvPolynomial.pderiv i0 (g β)) hdg_ker α' hα'_le
            have hder := congrArg (MvPolynomial.pderiv i0) hstep1
            rw [map_sum, map_zero] at hder
            have hexp : ∑ β : Mon n d, MvPolynomial.pderiv i0
                  (g β * taylorCoeff MvPolynomial.X α' (fun i => (β.1 i).val)) =
                (∑ β : Mon n d, MvPolynomial.pderiv i0 (g β) *
                  taylorCoeff MvPolynomial.X α' (fun i => (β.1 i).val)) +
                ((α' i0 + 1 : ℕ) : Q) *
                  ∑ β : Mon n d, g β * taylorCoeff MvPolynomial.X α (fun i => (β.1 i).val) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [MvPolynomial.pderiv_mul, pderiv_taylorCoeff, hα_upd]
              ring
            rw [hexp, hstep2, zero_add] at hder
            have hne_nat : ((α' i0 + 1 : ℕ) : Q) ≠ 0 := by
              rw [← map_natCast MvPolynomial.C]
              intro h0
              have : ((α' i0 + 1 : ℕ) : ℂ) = 0 := MvPolynomial.C_injective _ _ (by simpa using h0)
              exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) this
            rcases mul_eq_zero.mp hder with h1 | h2
            · exact absurd h1 hne_nat
            · exact h2
      have hc_ker : MAw *ᵥ c = 0 := hMAw_ker c hc_rows
      have hmj0_top : 0 ≤ m j0 := hm0
      have htop := hind d c hc_ker (fun i => (β0.1 i).val) (by rw [β0.2]; omega)
      have htop_eq : ∑ β : Mon n d, c β *
          taylorCoeff (MvPolynomial.X : Fin (n + 1) → Q) (fun i => (β0.1 i).val)
            (fun i => (β.1 i).val) = Δw := by
        rw [Finset.sum_eq_single β0]
        · rw [taylorCoeff_same_degree _ _ _ rfl, if_pos rfl, mul_one, hc_β0]
        · intro β _ hne
          have hfn_ne : (fun i => (β0.1 i).val) ≠ (fun i => (β.1 i).val) := fun heq =>
            hne (Subtype.ext (funext fun i => Fin.ext (congr_fun heq i).symm))
          rw [taylorCoeff_same_degree _ _ _ (by rw [β0.2, β.2]), if_neg hfn_ne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ β0) h
      rw [htop_eq] at htop
      exact hΔw_ne htop

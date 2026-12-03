import OMAStatements.S_mo_263964
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-263964`: The `𝔫`-adic and `𝔪`-adic topologies on `LinRec` over `ℂ` differ

Over `k = ℂ`, we show that `npow ℂ 2` does not contain `A ∩ mpow ℂ i` for any `i : ℕ`.
The basis sequences `e α m n = (n.descFactorial m) * α ^ (n - m)` are linearly independent over `ℂ`,
span a subspace `E` containing every linearly recursive sequence (via factorization over `ℂ` of the
annihilating shift polynomial), and satisfy `hmul (e α m) (e β k) = e (α + β) (m + k)`.
The linear functional `D₂ : E →ₗ[ℂ] ℂ` defined on the basis by `e α m ↦ if m = 0 then α else 0`
satisfies the Leibniz rule `D₂ (hmul u v) = v 0 * D₂ u + u 0 * D₂ v`, hence vanishes on `npow ℂ 2`.
Yet for any `i : ℕ`, the eventually constant sequence `f n = if n < i then 0 else 1` satisfies
`LinRec f` and `f ∈ mpow ℂ i`, while `f = e 1 0 - ∑ m < i, (m!)⁻¹ • e 0 m` gives `D₂ f = 1 ≠ 0`,
so `f ∉ npow ℂ 2`.
-/

open OMA.S_mo_263964
open scoped Polynomial

private def eSeq (α : ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => (n.descFactorial m : ℂ) * α ^ (n - m)

private def ESub : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ (Set.range (fun p : ℂ × ℕ => eSeq p.1 p.2))

private def shift : Module.End ℂ (ℕ → ℂ) where
  toFun g n := g (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow_apply (r : ℕ) (g : ℕ → ℂ) (n : ℕ) :
    (shift ^ r) g n = g (n + r) := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change g (n + r + 1) = g (n + (r + 1))
    congr 1

private lemma aeval_X_sub_C_apply (α : ℂ) (g : ℕ → ℂ) :
    Polynomial.aeval shift (Polynomial.X - Polynomial.C α) g = shift g - α • g := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply]

private lemma aeval_X_sub_C_eSeq_zero (α : ℂ) :
    Polynomial.aeval shift (Polynomial.X - Polynomial.C α) (eSeq α 0) = 0 := by
  rw [aeval_X_sub_C_apply]
  funext n
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, shift, LinearMap.coe_mk,
    AddHom.coe_mk, eSeq, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ']
  ring

private lemma aeval_X_sub_C_eSeq_succ (α : ℂ) (m : ℕ) :
    Polynomial.aeval shift (Polynomial.X - Polynomial.C α) (eSeq α (m + 1)) =
      ((m + 1 : ℕ) : ℂ) • eSeq α m := by
  rw [aeval_X_sub_C_apply]
  funext n
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift, LinearMap.coe_mk, AddHom.coe_mk, eSeq]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have h1 : (n + 1).descFactorial (m + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h2 : n.descFactorial (m + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h3 : n.descFactorial m = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    simp only [h1, h2, h3, Nat.cast_zero, zero_mul, mul_zero, sub_self]
  · have h2 : n.descFactorial (n + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [h2, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul,
      mul_zero, sub_zero, Nat.factorial_succ, Nat.cast_mul]
  · have hsub1 : n + 1 - (m + 1) = n - m := by omega
    have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub1, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have hpow : α * α ^ (n - (m + 1)) = α ^ (n - m) := by rw [hsub2, pow_succ']
    have hcast_sub : ((n - m : ℕ) : ℂ) = (n : ℂ) - (m : ℂ) := Nat.cast_sub (by omega)
    push_cast
    rw [hcast_sub]
    linear_combination -(n.descFactorial m : ℂ) * ((n : ℂ) - (m : ℂ)) * hpow

private lemma aeval_X_sub_C_pow_eSeq (α : ℂ) (k m : ℕ) :
    Polynomial.aeval shift ((Polynomial.X - Polynomial.C α) ^ k) (eSeq α m) =
      if k ≤ m then (m.descFactorial k : ℂ) • eSeq α (m - k) else 0 := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, map_one, Module.End.one_apply, Nat.zero_le, if_true,
      Nat.descFactorial_zero, Nat.cast_one, one_smul, Nat.sub_zero]
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih]
    split_ifs with h1 h2
    · have hmk : m - k = (m - (k + 1)) + 1 := by omega
      rw [hmk, map_smul, aeval_X_sub_C_eSeq_succ, smul_smul]
      congr 1
      rw [Nat.descFactorial_succ, Nat.cast_mul]
      have hcast : ((m - k : ℕ) : ℂ) = ((m - (k + 1) + 1 : ℕ) : ℂ) := by rw [hmk]
      rw [hcast, mul_comm]
    · have hmk : m = k := by omega
      subst hmk
      rw [Nat.sub_self, map_smul, aeval_X_sub_C_eSeq_zero, smul_zero]
    · omega
    · rw [map_zero]

private lemma aeval_poly_eSeq_zero (α : ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval shift P (eSeq α 0) = (Polynomial.eval α P) • eSeq α 0 := by
  have hshift : shift (eSeq α 0) = α • eSeq α 0 := by
    have h := aeval_X_sub_C_eSeq_zero α
    rw [aeval_X_sub_C_apply, sub_eq_zero] at h
    exact h
  have hpow : ∀ n : ℕ, (shift ^ n) (eSeq α 0) = (α ^ n) • eSeq α 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hshift, smul_smul, pow_succ]
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  · intro n a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Module.End.mul_apply, Module.algebraMap_end_apply, hpow n, smul_smul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma eSeq_mem_ESub (α : ℂ) (m : ℕ) : eSeq α m ∈ ESub :=
  Submodule.subset_span ⟨(α, m), rfl⟩

private lemma surj_shift_sub (α : ℂ) :
    ∀ h ∈ ESub, ∃ u ∈ ESub, Polynomial.aeval shift (Polynomial.X - Polynomial.C α) u = h := by
  intro h hh
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨⟨β, m⟩, rfl⟩
    by_cases hβα : β = α
    · subst hβα
      refine ⟨(((m + 1 : ℕ) : ℂ)⁻¹) • eSeq β (m + 1),
        Submodule.smul_mem ESub _ (eSeq_mem_ESub β (m + 1)), ?_⟩
      rw [map_smul, aeval_X_sub_C_eSeq_succ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_smul]
    · have hne : β - α ≠ 0 := sub_ne_zero.mpr hβα
      induction m with
      | zero =>
        refine ⟨(β - α)⁻¹ • eSeq β 0, Submodule.smul_mem ESub _ (eSeq_mem_ESub β 0), ?_⟩
        rw [map_smul, aeval_poly_eSeq_zero, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, smul_smul, inv_mul_cancel₀ hne, one_smul]
      | succ m ih =>
        obtain ⟨w, hwE, hw⟩ := ih
        refine ⟨(β - α)⁻¹ • (eSeq β (m + 1) - ((m + 1 : ℕ) : ℂ) • w),
          Submodule.smul_mem ESub _
            (Submodule.sub_mem ESub (eSeq_mem_ESub β (m + 1)) (Submodule.smul_mem ESub _ hwE)), ?_⟩
        have hstep : Polynomial.aeval shift (Polynomial.X - Polynomial.C α) (eSeq β (m + 1)) =
            ((m + 1 : ℕ) : ℂ) • eSeq β m + (β - α) • eSeq β (m + 1) := by
          have hdecomp : Polynomial.X - Polynomial.C α =
              (Polynomial.X - Polynomial.C β) + Polynomial.C (β - α) := by
            rw [map_sub]; ring
          rw [hdecomp, map_add, LinearMap.add_apply, aeval_X_sub_C_eSeq_succ,
            Polynomial.aeval_C, Module.algebraMap_end_apply]
        rw [map_smul, map_sub, map_smul, hstep, hw]
        simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · exact ⟨0, Submodule.zero_mem ESub, map_zero _⟩
  · rintro x y _ _ ⟨ux, huxE, hux⟩ ⟨uy, huyE, huy⟩
    exact ⟨ux + uy, Submodule.add_mem ESub huxE huyE, by rw [map_add, hux, huy]⟩
  · rintro a x _ ⟨ux, huxE, hux⟩
    exact ⟨a • ux, Submodule.smul_mem ESub a huxE, by rw [map_smul, hux]⟩

private lemma aeval_eq_zero_mem_ESub (d : ℕ) :
    ∀ (P : ℂ[X]), P ≠ 0 → P.natDegree ≤ d →
      ∀ g : ℕ → ℂ, Polynomial.aeval shift P g = 0 → g ∈ ESub := by
  induction d with
  | zero =>
    intro P hP0 hdeg g hann
    have hdeg0 : P.natDegree = 0 := by omega
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hPC
      exact hP0 hPC
    rw [hPC, Polynomial.aeval_C, Module.algebraMap_end_apply] at hann
    have hg0 : g = 0 := (smul_eq_zero.mp hann).resolve_left hc0
    rw [hg0]
    exact Submodule.zero_mem ESub
  | succ d ih =>
    intro P hP0 hdeg g hann
    by_cases hdeg0 : P.natDegree = 0
    · exact ih P hP0 (by omega) g hann
    · have hdeg_ne0 : P.degree ≠ 0 := fun h =>
        hdeg0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg_ne0
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα
      have hQ0 : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ
        exact hP0 hQ
      have hQdeg : Q.natDegree ≤ d := by
        have hmul := (Polynomial.monic_X_sub_C α).natDegree_mul' hQ0
        rw [← hQ, Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hQann : Polynomial.aeval shift Q
          (Polynomial.aeval shift (Polynomial.X - Polynomial.C α) g) = 0 := by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, ← hQ]
        exact hann
      have hhE : Polynomial.aeval shift (Polynomial.X - Polynomial.C α) g ∈ ESub :=
        ih Q hQ0 hQdeg _ hQann
      obtain ⟨u, huE, hu⟩ := surj_shift_sub α _ hhE
      have hker : Polynomial.aeval shift (Polynomial.X - Polynomial.C α) (g - u) = 0 := by
        rw [map_sub, hu, sub_self]
      have hrec : ∀ n, (g - u) (n + 1) = α * (g - u) n := by
        intro n
        have hval := congr_fun hker n
        rw [aeval_X_sub_C_apply] at hval
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, shift,
          LinearMap.coe_mk, AddHom.coe_mk] at hval
        exact sub_eq_zero.mp hval
      have hgu : g - u = ((g - u) 0) • eSeq α 0 := by
        funext n
        induction n with
        | zero =>
          simp only [Pi.smul_apply, smul_eq_mul, eSeq, Nat.descFactorial_zero, Nat.cast_one,
            Nat.sub_zero, pow_zero, mul_one]
        | succ n ihn =>
          rw [hrec n, ihn]
          simp only [Pi.smul_apply, smul_eq_mul, eSeq, Nat.descFactorial_zero, Nat.cast_one,
            one_mul, Nat.sub_zero, pow_succ']
          ring
      have hguE : g - u ∈ ESub := by
        rw [hgu]
        exact Submodule.smul_mem ESub _ (eSeq_mem_ESub α 0)
      have hsum : g = (g - u) + u := by abel
      rw [hsum]
      exact Submodule.add_mem ESub hguE huE

private lemma linRec_mem_ESub {g : ℕ → ℂ} (hg : LinRec g) : g ∈ ESub := by
  obtain ⟨r, c, hrec⟩ := hg
  let P : ℂ[X] := Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ i.val
  have hP0 : P ≠ 0 := by
    intro h0
    have hcr : P.coeff r = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff_sum : (∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ i.val).coeff r = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (ne_of_gt i.isLt), mul_zero]
    have h1 : P.coeff r = 1 := by
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, hcoeff_sum, sub_zero]
    rw [h1] at hcr
    exact one_ne_zero hcr
  have hann : Polynomial.aeval shift P g = 0 := by
    funext n
    simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, shift_pow_apply]
    exact sub_eq_zero.mpr (hrec n)
  exact aeval_eq_zero_mem_ESub P.natDegree P hP0 le_rfl g hann

private lemma eSeq_linearIndependent :
    LinearIndependent ℂ (fun p : ℂ × ℕ => eSeq p.1 p.2) := by
  classical
  rw [linearIndependent_iff']
  suffices ∀ n : ℕ, ∀ s : Finset (ℂ × ℕ), s.card ≤ n →
      ∀ c : ℂ × ℕ → ℂ, ∑ p ∈ s, c p • eSeq p.1 p.2 = 0 → ∀ p ∈ s, c p = 0 by
    intro s c hc p hp
    exact this s.card s le_rfl c hc p hp
  intro n
  induction n with
  | zero =>
    intro s hcard _ _ p hp
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  | succ n ih =>
    intro s hcard c hc p hp
    have hs_ne : s.Nonempty := ⟨p, hp⟩
    obtain ⟨p₀, hp₀⟩ := hs_ne
    let α := p₀.1
    let sα := s.filter (fun q => q.1 = α)
    have hsα_ne : sα.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
    obtain ⟨pM, hpM_mem, hpM_max⟩ := Finset.exists_max_image sα Prod.snd hsα_ne
    have hpM_s : pM ∈ s := (Finset.mem_filter.mp hpM_mem).1
    have hpM_fst : pM.1 = α := (Finset.mem_filter.mp hpM_mem).2
    let M := pM.2
    let B : Finset ℂ := (s.image Prod.fst).erase α
    let N : ℕ := s.sup Prod.snd + 1
    let Q : ℂ[X] := ∏ β ∈ B, (Polynomial.X - Polynomial.C β) ^ N
    let L : Module.End ℂ (ℕ → ℂ) := Polynomial.aeval shift (Q * (Polynomial.X - Polynomial.C α) ^ M)
    have hL_zero : ∀ q ∈ s, q ≠ pM → L (eSeq q.1 q.2) = 0 := by
      intro q hq hqne
      by_cases hqα : q.1 = α
      · have hq_lt : q.2 < M := by
          have hq_in : q ∈ sα := Finset.mem_filter.mpr ⟨hq, hqα⟩
          have hle : q.2 ≤ M := hpM_max q hq_in
          have hne2 : q.2 ≠ M := fun heq => hqne (Prod.ext (hqα.trans hpM_fst.symm) heq)
          omega
        dsimp only [L]
        rw [map_mul, Module.End.mul_apply, hqα, aeval_X_sub_C_pow_eSeq,
          if_neg (not_le_of_gt hq_lt), map_zero]
      · have hqB : q.1 ∈ B := Finset.mem_erase.mpr ⟨hqα, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
        have hdvd : (Polynomial.X - Polynomial.C q.1) ^ N ∣ Q :=
          Finset.dvd_prod_of_mem (fun β => (Polynomial.X - Polynomial.C β) ^ N) hqB
        obtain ⟨R, hR⟩ := hdvd
        have hq_lt : q.2 < N := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hq)
        have hfact : Q * (Polynomial.X - Polynomial.C α) ^ M =
            (R * (Polynomial.X - Polynomial.C α) ^ M) * (Polynomial.X - Polynomial.C q.1) ^ N := by
          rw [hR]; ring
        dsimp only [L]
        rw [hfact, map_mul, Module.End.mul_apply, aeval_X_sub_C_pow_eSeq,
          if_neg (not_le_of_gt hq_lt), map_zero]
    have hL_pM : L (eSeq pM.1 pM.2) = ((M.factorial : ℂ) * Q.eval α) • eSeq α 0 := by
      simp only [L, map_mul, Module.End.mul_apply, hpM_fst, M, aeval_X_sub_C_pow_eSeq, le_rfl,
        if_true, Nat.descFactorial_self, Nat.sub_self, map_smul, aeval_poly_eSeq_zero, smul_smul]
    have hL_sum : L (∑ q ∈ s, c q • eSeq q.1 q.2) = c pM • L (eSeq pM.1 pM.2) := by
      rw [map_sum, Finset.sum_eq_single pM]
      · rw [map_smul]
      · intro q hq hqne
        rw [map_smul, hL_zero q hq hqne, smul_zero]
      · intro hnot; exact absurd hpM_s hnot
    have hzero : c pM • (((M.factorial : ℂ) * Q.eval α) • eSeq α 0) = 0 := by
      rw [← hL_pM, ← hL_sum, hc, map_zero]
    have hval0 := congr_fun hzero 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, eSeq, Nat.descFactorial_zero,
      Nat.cast_one, Nat.sub_zero, pow_zero, mul_one] at hval0
    have hQeval : Q.eval α ≠ 0 := by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun β hβ => pow_ne_zero N ?_
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      exact sub_ne_zero.mpr (Ne.symm hne)
    have hfac_ne : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    have hcpM : c pM = 0 := (mul_eq_zero.mp hval0).resolve_right (mul_ne_zero hfac_ne hQeval)
    by_cases hppM : p = pM
    · rw [hppM]; exact hcpM
    · have hsum_erase : ∑ q ∈ s.erase pM, c q • eSeq q.1 q.2 = 0 := by
        have hadd := Finset.add_sum_erase s (fun q => c q • eSeq q.1 q.2) hpM_s
        rw [hcpM, zero_smul, zero_add] at hadd
        exact hadd.trans hc
      have hcard_erase : (s.erase pM).card ≤ n := by
        have hlt := Finset.card_erase_lt_of_mem hpM_s
        omega
      exact ih (s.erase pM) hcard_erase c hsum_erase p (Finset.mem_erase.mpr ⟨hppM, hp⟩)

private lemma descFactorial_mul_factorial {a b : ℕ} (h : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm b.factorial,
    Nat.choose_mul_factorial_mul_factorial h]

private lemma hmul_eSeq (α β : ℂ) (m k : ℕ) :
    hmul (eSeq α m) (eSeq β k) = eSeq (α + β) (m + k) := by
  funext n
  simp only [hmul, eSeq]
  by_cases hlt : n < m + k
  · have hR : n.descFactorial (m + k) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    rw [hR, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hrm : r < m
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hrm, Nat.cast_zero, zero_mul, mul_zero, zero_mul]
    · have hnr : n - r < k := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnr, Nat.cast_zero, zero_mul, mul_zero]
  · set d := n - (m + k)
    have hn : n = m + k + d := by omega
    have hsub : (Finset.range (d + 1)).image (fun t => m + t) ⊆ Finset.range (n + 1) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht ⊢
      omega
    have hsum1 :
        ∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℂ) * ((r.descFactorial m : ℂ) * α ^ (r - m)) *
              (((n - r).descFactorial k : ℂ) * β ^ (n - r - k)) =
          ∑ r ∈ (Finset.range (d + 1)).image (fun t => m + t),
            (n.choose r : ℂ) * ((r.descFactorial m : ℂ) * α ^ (r - m)) *
              (((n - r).descFactorial k : ℂ) * β ^ (n - r - k)) := by
      symm
      refine Finset.sum_subset hsub fun r hr hnot => ?_
      rw [Finset.mem_range] at hr
      by_cases hrm : r < m
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hrm, Nat.cast_zero, zero_mul, mul_zero, zero_mul]
      · have hgt : m + d < r := by
          by_contra hle
          apply hnot
          exact Finset.mem_image.mpr ⟨r - m, Finset.mem_range.mpr (by omega), by omega⟩
        have hnr : n - r < k := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnr, Nat.cast_zero, zero_mul, mul_zero]
    rw [hsum1, Finset.sum_image (fun a _ b _ hab => by omega)]
    have hterm : ∀ t ∈ Finset.range (d + 1),
        (n.choose (m + t) : ℂ) * (((m + t).descFactorial m : ℂ) * α ^ (m + t - m)) *
            (((n - (m + t)).descFactorial k : ℂ) * β ^ (n - (m + t) - k)) =
          (n.descFactorial (m + k) : ℂ) * (α ^ t * β ^ (d - t) * (d.choose t : ℂ)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have htd : t ≤ d := by omega
      have h1 : m + t - m = t := by omega
      have h2 : n - (m + t) = k + (d - t) := by omega
      have h3 : k + (d - t) - k = d - t := by omega
      rw [h1, h2, h3]
      have hnat : n.choose (m + t) * (m + t).descFactorial m * (k + (d - t)).descFactorial k =
          n.descFactorial (m + k) * d.choose t := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (d - t)))
        have ha1 : (m + t).descFactorial m * t.factorial = (m + t).factorial := by
          simpa only [h1] using descFactorial_mul_factorial (by omega : m ≤ m + t)
        have ha2 : (k + (d - t)).descFactorial k * (d - t).factorial = (k + (d - t)).factorial := by
          simpa only [h3] using descFactorial_mul_factorial (by omega : k ≤ k + (d - t))
        have ha3 : n.descFactorial (m + k) * d.factorial = n.factorial := by
          simpa only [show n - (m + k) = d by omega] using
            descFactorial_mul_factorial (by omega : m + k ≤ n)
        have ha4 : n.choose (m + t) * (m + t).factorial * (k + (d - t)).factorial = n.factorial := by
          simpa only [h2] using Nat.choose_mul_factorial_mul_factorial (by omega : m + t ≤ n)
        have ha5 : d.choose t * t.factorial * (d - t).factorial = d.factorial :=
          Nat.choose_mul_factorial_mul_factorial htd
        calc (n.choose (m + t) * (m + t).descFactorial m * (k + (d - t)).descFactorial k) *
                (t.factorial * (d - t).factorial)
            = n.choose (m + t) * ((m + t).descFactorial m * t.factorial) *
                ((k + (d - t)).descFactorial k * (d - t).factorial) := by ring
          _ = n.choose (m + t) * (m + t).factorial * (k + (d - t)).factorial := by rw [ha1, ha2]
          _ = n.factorial := ha4
          _ = n.descFactorial (m + k) * d.factorial := ha3.symm
          _ = n.descFactorial (m + k) * (d.choose t * t.factorial * (d - t).factorial) := by rw [ha5]
          _ = (n.descFactorial (m + k) * d.choose t) * (t.factorial * (d - t).factorial) := by ring
      have hcast : (n.choose (m + t) : ℂ) * ((m + t).descFactorial m : ℂ) *
          ((k + (d - t)).descFactorial k : ℂ) = (n.descFactorial (m + k) : ℂ) * (d.choose t : ℂ) := by
        exact_mod_cast hnat
      linear_combination (α ^ t * β ^ (d - t)) * hcast
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow α β d]

private lemma hmul_add_left (f₁ f₂ g : ℕ → ℂ) :
    hmul (f₁ + f₂) g = hmul f₁ g + hmul f₂ g := by
  funext n
  simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_smul_left (c : ℂ) (f g : ℕ → ℂ) :
    hmul (c • f) g = c • hmul f g := by
  funext n
  simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_add_right (f g₁ g₂ : ℕ → ℂ) :
    hmul f (g₁ + g₂) = hmul f g₁ + hmul f g₂ := by
  funext n
  simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_smul_right (c : ℂ) (f g : ℕ → ℂ) :
    hmul f (c • g) = c • hmul f g := by
  funext n
  simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_zero_left (g : ℕ → ℂ) : hmul (0 : ℕ → ℂ) g = 0 := by
  funext n
  simp only [hmul, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]

private lemma hmul_zero_right (f : ℕ → ℂ) : hmul f (0 : ℕ → ℂ) = 0 := by
  funext n
  simp only [hmul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma hmul_mem_ESub {u v : ℕ → ℂ} (hu : u ∈ ESub) (hv : v ∈ ESub) :
    hmul u v ∈ ESub := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨⟨α, m⟩, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨β, k⟩, rfl⟩
      rw [hmul_eSeq]
      exact eSeq_mem_ESub (α + β) (m + k)
    · rw [hmul_zero_right]; exact Submodule.zero_mem ESub
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [hmul_add_right]; exact Submodule.add_mem ESub hy₁ hy₂
    · intro c y _ hy
      rw [hmul_smul_right]; exact Submodule.smul_mem ESub c hy
  · rw [hmul_zero_left]; exact Submodule.zero_mem ESub
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [hmul_add_left]; exact Submodule.add_mem ESub hx₁ hx₂
  · intro c x _ hx
    rw [hmul_smul_left]; exact Submodule.smul_mem ESub c hx

private lemma mem_mpow_of_vanish :
    ∀ (i : ℕ) (g : ℕ → ℂ), (∀ n < i, g n = 0) → g ∈ mpow ℂ i := by
  intro i
  induction i with
  | zero =>
    intro g _
    exact Submodule.mem_top
  | succ i ih =>
    intro g hg
    let δ₁ : ℕ → ℂ := fun n => if n = 1 then 1 else 0
    let h : ℕ → ℂ := fun n => g (n + 1) / ((n + 1 : ℕ) : ℂ)
    have hδ0 : δ₁ 0 = 0 := by simp only [δ₁]; rw [if_neg (by decide)]
    have hh_mem : h ∈ mpow ℂ i := ih h fun n hn => by
      simp only [h, hg (n + 1) (by omega), zero_div]
    have hmul_eq : g = hmul δ₁ h := by
      funext n
      match n with
      | 0 =>
        simp only [hmul, zero_add, Finset.range_one, Finset.sum_singleton, hδ0, mul_zero, zero_mul]
        exact hg 0 (Nat.zero_lt_succ i)
      | m + 1 =>
        simp only [hmul]
        rw [Finset.sum_eq_single 1]
        · simp only [δ₁, if_pos rfl, mul_one, Nat.choose_one_right, Nat.add_sub_cancel, h]
          exact (mul_div_cancel₀ (g (m + 1)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).symm
        · intro t _ ht
          simp only [δ₁, if_neg ht, mul_zero, zero_mul]
        · intro h1
          exact absurd (Finset.mem_range.mpr (by omega)) h1
    exact Submodule.subset_span ⟨δ₁, h, hδ0, hh_mem, hmul_eq⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263964.main) := by
  intro hmain
  have h2 := (hmain ℂ).2 2
  obtain ⟨i, hi⟩ := h2
  let b := Module.Basis.span eSeq_linearIndependent
  let D₂ : ↥ESub →ₗ[ℂ] ℂ := b.constr ℂ (fun p : ℂ × ℕ => if p.2 = 0 then p.1 else 0)
  have hD₂_eSeq : ∀ (α : ℂ) (m : ℕ),
      D₂ ⟨eSeq α m, eSeq_mem_ESub α m⟩ = if m = 0 then α else 0 := fun α m => by
    have hb : (⟨eSeq α m, eSeq_mem_ESub α m⟩ : ↥ESub) = b (α, m) :=
      (Module.Basis.span_apply eSeq_linearIndependent (α, m)).symm
    exact (congrArg D₂ hb).trans
      (b.constr_basis ℂ (fun p : ℂ × ℕ => if p.2 = 0 then p.1 else 0) (α, m))
  have heSeq0 : ∀ (α : ℂ) (m : ℕ), eSeq α m 0 = if m = 0 then 1 else 0 := fun α m => by
    cases m with
    | zero => simp [eSeq]
    | succ m => simp [eSeq]
  have hD₂_hmul : ∀ (u : ℕ → ℂ) (hu : u ∈ ESub) (v : ℕ → ℂ) (hv : v ∈ ESub),
      D₂ ⟨hmul u v, hmul_mem_ESub hu hv⟩ = v 0 * D₂ ⟨u, hu⟩ + u 0 * D₂ ⟨v, hv⟩ := by
    intro u hu
    refine Submodule.span_induction (p := fun u hu => ∀ (v : ℕ → ℂ) (hv : v ∈ ESub),
      D₂ ⟨hmul u v, hmul_mem_ESub hu hv⟩ = v 0 * D₂ ⟨u, hu⟩ + u 0 * D₂ ⟨v, hv⟩) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨α, m⟩, rfl⟩ v hv
      refine Submodule.span_induction (p := fun v hv =>
        D₂ ⟨hmul (eSeq α m) v, hmul_mem_ESub (eSeq_mem_ESub α m) hv⟩ =
          v 0 * D₂ ⟨eSeq α m, eSeq_mem_ESub α m⟩ + eSeq α m 0 * D₂ ⟨v, hv⟩) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨β, k⟩, rfl⟩
        have heq : (⟨hmul (eSeq α m) (eSeq β k),
            hmul_mem_ESub (eSeq_mem_ESub α m) (eSeq_mem_ESub β k)⟩ : ↥ESub) =
            ⟨eSeq (α + β) (m + k), eSeq_mem_ESub (α + β) (m + k)⟩ :=
          Subtype.ext (hmul_eSeq α β m k)
        dsimp only
        rw [heq, hD₂_eSeq, hD₂_eSeq, hD₂_eSeq, heSeq0, heSeq0]
        cases m <;> cases k <;> simp
      · have h0 : (⟨hmul (eSeq α m) 0, hmul_mem_ESub (eSeq_mem_ESub α m) (Submodule.zero_mem ESub)⟩ :
            ↥ESub) = 0 := Subtype.ext (hmul_zero_right _)
        rw [h0]
        change D₂ 0 = 0 * _ + _ * D₂ 0
        rw [map_zero, zero_mul, mul_zero, add_zero]
      · intro y₁ y₂ hy₁ hy₂ ihy₁ ihy₂
        have hadd : (⟨hmul (eSeq α m) (y₁ + y₂),
            hmul_mem_ESub (eSeq_mem_ESub α m) (Submodule.add_mem ESub hy₁ hy₂)⟩ : ↥ESub) =
            ⟨hmul (eSeq α m) y₁, hmul_mem_ESub (eSeq_mem_ESub α m) hy₁⟩ +
            ⟨hmul (eSeq α m) y₂, hmul_mem_ESub (eSeq_mem_ESub α m) hy₂⟩ :=
          Subtype.ext (hmul_add_right _ _ _)
        have hyadd : (⟨y₁ + y₂, Submodule.add_mem ESub hy₁ hy₂⟩ : ↥ESub) =
            ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
        rw [hadd, hyadd, map_add, map_add, ihy₁, ihy₂]
        simp only [Pi.add_apply]
        ring
      · intro c y hy ihy
        have hsm : (⟨hmul (eSeq α m) (c • y),
            hmul_mem_ESub (eSeq_mem_ESub α m) (Submodule.smul_mem ESub c hy)⟩ : ↥ESub) =
            c • ⟨hmul (eSeq α m) y, hmul_mem_ESub (eSeq_mem_ESub α m) hy⟩ :=
          Subtype.ext (hmul_smul_right _ _ _)
        have hysm : (⟨c • y, Submodule.smul_mem ESub c hy⟩ : ↥ESub) = c • ⟨y, hy⟩ := rfl
        rw [hsm, hysm, map_smul, map_smul, ihy]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    · intro v hv
      have h0 : (⟨hmul 0 v, hmul_mem_ESub (Submodule.zero_mem ESub) hv⟩ : ↥ESub) = 0 :=
        Subtype.ext (hmul_zero_left _)
      rw [h0]
      change D₂ 0 = _ * D₂ 0 + 0 * _
      rw [map_zero, mul_zero, zero_mul, add_zero]
    · intro x₁ x₂ hx₁ hx₂ ihx₁ ihx₂ v hv
      have hadd : (⟨hmul (x₁ + x₂) v, hmul_mem_ESub (Submodule.add_mem ESub hx₁ hx₂) hv⟩ : ↥ESub) =
          ⟨hmul x₁ v, hmul_mem_ESub hx₁ hv⟩ + ⟨hmul x₂ v, hmul_mem_ESub hx₂ hv⟩ :=
        Subtype.ext (hmul_add_left _ _ _)
      have hxadd : (⟨x₁ + x₂, Submodule.add_mem ESub hx₁ hx₂⟩ : ↥ESub) =
          ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ := rfl
      rw [hadd, hxadd, map_add, map_add, ihx₁ v hv, ihx₂ v hv]
      simp only [Pi.add_apply]
      ring
    · intro c x hx ihx v hv
      have hsm : (⟨hmul (c • x) v, hmul_mem_ESub (Submodule.smul_mem ESub c hx) hv⟩ : ↥ESub) =
          c • ⟨hmul x v, hmul_mem_ESub hx hv⟩ :=
        Subtype.ext (hmul_smul_left _ _ _)
      have hxsm : (⟨c • x, Submodule.smul_mem ESub c hx⟩ : ↥ESub) = c • ⟨x, hx⟩ := rfl
      rw [hsm, hxsm, map_smul, map_smul, ihx v hv]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hnpow0 : npow ℂ 0 ≤ ESub := by
    rw [npow, Submodule.span_le]
    intro g hg
    exact linRec_mem_ESub hg
  have hnpow1 : ∀ h ∈ npow ℂ 1, h ∈ ESub ∧ h 0 = 0 := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨g, u, hg_lr, hg0, hu, rfl⟩
      refine ⟨hmul_mem_ESub (linRec_mem_ESub hg_lr) (hnpow0 hu), ?_⟩
      simp only [hmul, zero_add, Finset.range_one, Finset.sum_singleton, hg0, mul_zero, zero_mul]
    · exact ⟨Submodule.zero_mem ESub, rfl⟩
    · rintro x y _ _ ⟨hxE, hx0⟩ ⟨hyE, hy0⟩
      exact ⟨Submodule.add_mem ESub hxE hyE, by simp only [Pi.add_apply, hx0, hy0, add_zero]⟩
    · rintro c x _ ⟨hxE, hx0⟩
      exact ⟨Submodule.smul_mem ESub c hxE, by simp only [Pi.smul_apply, smul_eq_mul, hx0, mul_zero]⟩
  have hnpow2 : ∀ x ∈ npow ℂ 2, ∃ hx : x ∈ ESub, D₂ ⟨x, hx⟩ = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, h, hg_lr, hg0, hh1, rfl⟩
      have hgE : g ∈ ESub := linRec_mem_ESub hg_lr
      obtain ⟨hhE, hh0⟩ := hnpow1 h hh1
      refine ⟨hmul_mem_ESub hgE hhE, ?_⟩
      rw [hD₂_hmul g hgE h hhE, hh0, hg0, zero_mul, zero_mul, add_zero]
    · exact ⟨Submodule.zero_mem ESub, map_zero D₂⟩
    · rintro x y _ _ ⟨hxE, hDx⟩ ⟨hyE, hDy⟩
      refine ⟨Submodule.add_mem ESub hxE hyE, ?_⟩
      have hadd : (⟨x + y, Submodule.add_mem ESub hxE hyE⟩ : ↥ESub) = ⟨x, hxE⟩ + ⟨y, hyE⟩ := rfl
      rw [hadd, map_add, hDx, hDy, add_zero]
    · rintro c x _ ⟨hxE, hDx⟩
      refine ⟨Submodule.smul_mem ESub c hxE, ?_⟩
      have hsm : (⟨c • x, Submodule.smul_mem ESub c hxE⟩ : ↥ESub) = c • ⟨x, hxE⟩ := rfl
      rw [hsm, map_smul, hDx, smul_zero]
  let f : ℕ → ℂ := fun n => if n < i then 0 else 1
  have hf_lr : LinRec f := by
    refine ⟨i + 1, fun t => if t.val = i then 1 else 0, fun n => ?_⟩
    rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (i + 1))]
    · simp [f, if_neg (by omega : ¬ (n + (i + 1) < i)),
        if_neg (by omega : ¬ (n + i < i))]
    · intro t _ ht
      have hne : t.val ≠ i := fun h => ht (Fin.ext h)
      simp only [if_neg hne, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hf_mpow : f ∈ mpow ℂ i := mem_mpow_of_vanish i f fun n hn => by simp only [f, if_pos hn]
  have hf_npow2 : f ∈ npow ℂ 2 := hi f hf_lr hf_mpow
  obtain ⟨hfE, hDf0⟩ := hnpow2 f hf_npow2
  have hf_decomp : f = eSeq 1 0 - ∑ m ∈ Finset.range i, ((m.factorial : ℂ)⁻¹) • eSeq 0 m := by
    funext n
    simp only [f, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have he1 : eSeq 1 0 n = 1 := by
      simp only [eSeq, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, one_pow]
    have hterm : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹) * eSeq 0 m n = if n = m then 1 else 0 := by
      intro m
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · simp only [eSeq, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul,
          mul_zero, if_neg (ne_of_lt hlt)]
      · have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        simp [eSeq, Nat.descFactorial_self, inv_mul_cancel₀ hfn]
      · simp only [eSeq, zero_pow (by omega : n - m ≠ 0), mul_zero,
          if_neg (ne_of_gt hgt)]
    simp_rw [hterm]
    rw [he1]
    by_cases hni : n < i
    · rw [if_pos hni, Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; exact if_neg (Ne.symm hmn)
      · intro hnot; exact absurd (Finset.mem_range.mpr hni) hnot
    · rw [if_neg hni, Finset.sum_eq_zero, sub_zero]
      intro m hm
      rw [Finset.mem_range] at hm
      exact if_neg (by omega)
  have hf_sub : (⟨f, hfE⟩ : ↥ESub) =
      ⟨eSeq 1 0, eSeq_mem_ESub 1 0⟩ -
        ∑ m ∈ Finset.range i, ((m.factorial : ℂ)⁻¹) • (⟨eSeq 0 m, eSeq_mem_ESub 0 m⟩ : ↥ESub) := by
    apply Subtype.ext
    rw [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum]
    simp [hf_decomp]
  have hDf1 : D₂ ⟨f, hfE⟩ = 1 := by
    rw [hf_sub, map_sub, map_sum, hD₂_eSeq, if_pos rfl]
    have hsum0 : ∑ m ∈ Finset.range i,
        D₂ (((m.factorial : ℂ)⁻¹) • (⟨eSeq 0 m, eSeq_mem_ESub 0 m⟩ : ↥ESub)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [map_smul, hD₂_eSeq]
      cases m <;> simp
    rw [hsum0, sub_zero]
  rw [hDf1] at hDf0
  exact one_ne_zero hDf0

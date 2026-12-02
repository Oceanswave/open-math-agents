import OMAStatements.S_arxiv_2302_09354

-- Credit: @Oceanswave

/-!
Each quantum integer `[m + 1] = 1 + t + ⋯ + t^m` evaluates to `m + 1 ≠ 0` at `t = 1` as a
polynomial in `ℚ[X]`, so it and every quantum factorial `[n]!` are nonzero in `RatFunc ℚ`.
By induction on `n`, the product `gaussProd n j` telescopes to the quantum multinomial coefficient
`qfact (∑ i, j i) / ∏ i, qfact (j i)`, which is manifestly invariant under permuting `j` by `ω`.
-/

open OMA.S_arxiv_2302_09354

private lemma qint_succ_ne_zero (m : ℕ) : qint (m + 1) ≠ 0 := by
  let p : Polynomial ℚ := ∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i
  have hp : qint (m + 1) = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
    simp only [qint, p, map_sum, map_pow, RatFunc.algebraMap_X]
  have hp0 : p ≠ 0 := by
    intro h
    have hev : Polynomial.eval (1 : ℚ) p = 0 := by rw [h, Polynomial.eval_zero]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hev
    exact Nat.succ_ne_zero m (Nat.cast_eq_zero.mp hev)
  rw [hp]
  intro h
  exact hp0 (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

private lemma qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  rw [qfact, Finset.prod_ne_zero_iff]
  intro i _
  exact qint_succ_ne_zero i

private lemma gaussProd_eq : ∀ (n : ℕ) (j : Fin n → ℕ),
    gaussProd n j = qfact (∑ i : Fin n, j i) / ∏ i : Fin n, qfact (j i)
  | 0, _ => by
    simp [gaussProd, qfact]
  | n + 1, j => by
    have hpref (k : Fin n) :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ k.castSucc), j i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), j i.castSucc := by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last n ≤ k.castSucc) := not_le.mpr (Fin.castSucc_lt_last k)
      simp [hlast]
    have hfull :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.last n), j i =
          ∑ i : Fin (n + 1), j i := by
      congr 1
      ext i
      simp [Fin.le_last]
    rw [gaussProd, Fin.prod_univ_castSucc]
    have h1 : (∏ k : Fin n,
        gauss (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ k.castSucc), j i)
          (j k.castSucc)) = gaussProd n (fun i => j i.castSucc) := by
      simp only [gaussProd, hpref]
    rw [h1, gaussProd_eq n (fun i => j i.castSucc), hfull, gauss]
    have hsub : (∑ i : Fin (n + 1), j i) - j (Fin.last n) = ∑ i : Fin n, j i.castSucc := by
      rw [Fin.sum_univ_castSucc, Nat.add_sub_cancel]
    rw [hsub, Fin.prod_univ_castSucc]
    have hS : qfact (∑ i : Fin n, j i.castSucc) ≠ 0 := qfact_ne_zero _
    calc
      qfact (∑ i : Fin n, j i.castSucc) / (∏ i : Fin n, qfact (j i.castSucc)) *
          (qfact (∑ i : Fin (n + 1), j i) /
            (qfact (j (Fin.last n)) * qfact (∑ i : Fin n, j i.castSucc)))
        = qfact (∑ i : Fin n, j i.castSucc) * qfact (∑ i : Fin (n + 1), j i) /
            ((∏ i : Fin n, qfact (j i.castSucc)) *
              (qfact (j (Fin.last n)) * qfact (∑ i : Fin n, j i.castSucc))) := by
          rw [div_mul_div_comm]
      _ = qfact (∑ i : Fin n, j i.castSucc) * qfact (∑ i : Fin (n + 1), j i) /
            (qfact (∑ i : Fin n, j i.castSucc) *
              ((∏ i : Fin n, qfact (j i.castSucc)) * qfact (j (Fin.last n)))) := by
          congr 1
          ring
      _ = qfact (∑ i : Fin (n + 1), j i) /
            ((∏ i : Fin n, qfact (j i.castSucc)) * qfact (j (Fin.last n))) :=
          mul_div_mul_left _ _ hS

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [gaussProd_eq, gaussProd_eq]
  congr 1
  · exact congrArg qfact (Equiv.sum_comp ω j).symm
  · exact (Equiv.prod_comp ω (fun i => qfact (j i))).symm

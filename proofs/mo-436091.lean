import OMAStatements.S_mo_436091
import Mathlib

-- Credit: @Oceanswave
/-! In dimension `n ≥ 2`, no uniform bound `|f y| ≤ C * M` can hold on a bounded convex set `K`
with nonempty interior for smooth functions vanishing at `k ≥ 2` points `x : Fin k → E` with
`‖iteratedFDeriv ℝ k f‖ ≤ M`. Using `n ≥ 2`, we choose a nonzero continuous linear functional `L`
with `L (x 0) = L (x 1)` and take the polynomial `f z = ∏ j ≠ 1, (L z - L (x j))` of degree
`k - 1`: it vanishes at all `k` points, has identically zero `k`-th Fréchet derivative, and is
nonzero on a dense subset of a ball inside `interior K`. -/

namespace OMA.S_mo_436091_Proof

private lemma iteratedDeriv_eval (m : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv m (fun t : ℝ => p.eval t) = fun t => (Polynomial.derivative^[m] p).eval t := by
  induction m generalizing p with
  | zero =>
    ext t
    simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ => p.eval t) = fun t => p.derivative.eval t :=
      funext fun t => p.deriv
    rw [hd, ih p.derivative]
    ext t
    rw [Function.iterate_succ_apply]

private lemma exists_linear_eq_on_two {n : ℕ} (hn : 2 ≤ n)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin n)),
      L w ≠ 0 ∧ L a = L b := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let d : EuclideanSpace ℝ (Fin n) := b - a
  let d0 : ℝ := d i0
  let d1 : ℝ := d i1
  let p0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i0
  let p1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i1
  have hba0 : d0 = b i0 - a i0 := by simp [d0, d]
  have hba1 : d1 = b i1 - a i1 := by simp [d1, d]
  by_cases hzero : d0 = 0 ∧ d1 = 0
  · refine ⟨p0, EuclideanSpace.single i0 (1 : ℝ), ?_, ?_⟩
    · simp [p0, EuclideanSpace.single]
    · simp only [p0, EuclideanSpace.coe_proj]
      linarith [hzero.1, hba0]
  · let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := d1 • p0 - d0 • p1
    let w : EuclideanSpace ℝ (Fin n) :=
      d1 • EuclideanSpace.single i0 (1 : ℝ) - d0 • EuclideanSpace.single i1 (1 : ℝ)
    refine ⟨L, w, ?_, ?_⟩
    · have hLw : L w = d1 ^ 2 + d0 ^ 2 := by
        simp [L, w, p0, p1, EuclideanSpace.single, h01, h01.symm]
        ring
      rw [hLw]
      intro hsq
      have h1 : d1 = 0 := by nlinarith
      have h0 : d0 = 0 := by nlinarith
      exact hzero ⟨h0, h1⟩
    · have hLd : L b - L a = 0 := by
        simp only [L, p0, p1, FunLike.coe_sub, Pi.sub_apply,
          FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
        have : d1 * b i0 - d0 * b i1 - (d1 * a i0 - d0 * a i1) =
            d1 * (b i0 - a i0) - d0 * (b i1 - a i1) := by ring
        rw [this, ← hba0, ← hba1]
        ring
      linarith

end OMA.S_mo_436091_Proof

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K _ _ hne _
  rintro ⟨C, hC⟩
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [j0, j1] at hv
  obtain ⟨L, w, hLw, hLeq⟩ := OMA.S_mo_436091_Proof.exists_linear_eq_on_two hn (x j0) (x j1)
  let S : Finset (Fin k) := Finset.univ.erase j1
  have hScard : S.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j1), Finset.card_univ, Fintype.card_fin]
  let P : Polynomial ℝ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (L (x j)))
  have hP_eval : ∀ t : ℝ, P.eval t = ∏ j ∈ S, (t - L (x j)) := by
    intro t
    simp [P, Polynomial.eval_prod]
  have hP_deg : P.natDegree < k := by
    have hle : P.natDegree ≤ ∑ j ∈ S, (Polynomial.X - Polynomial.C (L (x j))).natDegree :=
      Polynomial.natDegree_prod_le S (fun j => Polynomial.X - Polynomial.C (L (x j)))
    have hsum : ∑ j ∈ S, (Polynomial.X - Polynomial.C (L (x j))).natDegree = S.card := by
      simp
    omega
  have hP_cd : ∀ m : WithTop ℕ∞, ContDiff ℝ m (fun t : ℝ => P.eval t) := by
    intro m
    have heq : (fun t : ℝ => P.eval t) = fun t => ∏ j ∈ S, (t - L (x j)) := funext hP_eval
    rw [heq]
    exact contDiff_prod fun j _ => contDiff_id.sub contDiff_const
  let f : EuclideanSpace ℝ (Fin n) → ℝ := (fun t : ℝ => P.eval t) ∘ L
  have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    (hP_cd ((⊤ : ℕ∞) : WithTop ℕ∞)).comp L.contDiff
  have hf_zero : ∀ i : Fin k, f (x i) = 0 := by
    intro i
    change P.eval (L (x i)) = 0
    rw [hP_eval]
    by_cases hi : i = j1
    · rw [hi, ← hLeq]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j0⟩) ?_
      ring
    · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) ?_
      ring
  have hf_deriv : ∀ z : EuclideanSpace ℝ (Fin n), iteratedFDeriv ℝ k f z = 0 := by
    intro z
    rw [L.iteratedFDeriv_comp_right (hP_cd (k : WithTop ℕ∞)) z le_rfl]
    have h0 : iteratedFDeriv ℝ k (fun t : ℝ => P.eval t) (L z) = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hder := congrFun (OMA.S_mo_436091_Proof.iteratedDeriv_eval k P) (L z)
      rw [hder, Polynomial.iterate_derivative_eq_zero hP_deg]
      simp
    rw [h0]
    ext m
    simp
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z0 hz0
  have hw_ne : w ≠ 0 := fun h => hLw (by rw [h, map_zero])
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let δ : ℝ := r / (2 * ‖w‖)
  have hδ_pos : 0 < δ := div_pos hr (by positivity)
  let bad : Set ℝ := (fun j : Fin k => (L (x j) - L z0) / L w) '' (S : Set (Fin k))
  have hinf : (Set.Ioo (0 : ℝ) δ \ bad).Infinite :=
    (Set.Ioo_infinite hδ_pos).sdiff (S.finite_toSet.image _)
  obtain ⟨t, htIoo, htbad⟩ := hinf.nonempty
  let y : EuclideanSpace ℝ (Fin n) := z0 + t • w
  have hyK : y ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - z0 = t • w := add_sub_cancel_left z0 (t • w)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htIoo.1]
    have htw : t * ‖w‖ < r / 2 := by
      have hlt : t * ‖w‖ < δ * ‖w‖ := mul_lt_mul_of_pos_right htIoo.2 hw_pos
      have hdw : δ * ‖w‖ = r / 2 := by
        dsimp only [δ]
        rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hw_pos)]
      linarith
    linarith
  have hfy_ne : f y ≠ 0 := by
    change P.eval (L y) ≠ 0
    rw [hP_eval]
    refine Finset.prod_ne_zero_iff.mpr fun j hj hzero => ?_
    apply htbad
    refine ⟨j, hj, ?_⟩
    have hLy : L y = L z0 + t * L w := by
      simp [y, map_add, map_smul, smul_eq_mul]
    rw [hLy] at hzero
    exact (div_eq_iff hLw).mpr (by linarith)
  have hbound := hC f hf_cd hf_zero 0 (fun z _ => by rw [hf_deriv z, norm_zero]) y hyK
  have hpos : 0 < |f y| := abs_pos.mpr hfy_ne
  linarith

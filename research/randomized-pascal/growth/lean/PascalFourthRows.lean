import PascalFifthBase
import PascalFourthMoment

namespace PascalFourthRows
open MeasureTheory ProbabilityTheory Filter Finset PascalFlux PascalExpectation
open OMA.S_mo_479618 PascalFourthMoment

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool)

noncomputable def site (f : ℕ → ℝ) (n : ℕ) (j : ℤ) :=
  ∫ ω, f (cell (fun i => C i ω) n j) ∂μ

private theorem site_int (hm : ∀ i, Measurable (C i)) (f : ℕ → ℝ) (n : ℕ) (j : ℤ) :
    Integrable (fun ω => f (cell (fun i => C i ω) n j)) μ :=
  row_test μ C hm n (fun x => f (x j))

/-- Pass an inequality for one fresh coin through the actual history of the triangle. -/
theorem one_site {p r : ℝ} (hp : 0≤p) (hp' : p≤1) (hm : ∀ i, Measurable (C i))
    (hi : iIndepFun C μ) (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (f : ℕ → ℝ) (pair : ∀ a b, r*(f a+f b) ≤
      2*(p*f (combine true a b)+(1-p)*f (combine false a b))) (n : ℕ) (j : ℤ) :
    r*(site μ C f n (j-1)+site μ C f n j) ≤ 2*site μ C f (n+1) j := by
  let idx : Hist n ⊕ Unit → ℕ × ℕ := Sum.elim loc (fun _ => (n+1,j.natAbs))
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    · have h : a.1.val=n+1 := congrArg Prod.fst e
      have := a.1.isLt
      omega
    · have h : n+1=b.1.val := congrArg Prod.fst e
      have := b.1.isLt
      omega
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  let D (x : Hist n → Bool) (y : Unit → Bool) :=
    let a := cell (extend x) n (j-1)
    let b := cell (extend x) n j
    2*f (combine (y ()) a b)-r*(f a+f b)
  have avg (x : Hist n → Bool) : 0 ≤ ∑ y : Unit → Bool,
      (∏ i, if y i then p else 1-p)*D x y := by
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm,Fintype.sum_bool]
    have weighted (a b : ℕ) : 0 ≤ p*(2*f (combine true a b)-r*(f a+f b)) +
        (1-p)*(2*f (combine false a b)-r*(f a+f b)) := by
      linarith only [pair a b]
    simpa [D,Fintype.prod_unique,Equiv.funUnique,add_comm] using
      weighted (cell (extend x) n (j-1)) (cell (extend x) n j)
  have h := OMA.R_mo_479618_R1.past_future_nonneg μ p hp hp' (fun i => C (idx i))
    (fun _ => hm _) (hi.precomp inj) (fun i => law _) D avg
  have actual (ω : Ω) : D (fun i => C (idx (.inl i)) ω) (fun i => C (idx (.inr i)) ω) =
      2*f (cell (fun i => C i ω) (n+1) j) -
      r*(f (cell (fun i => C i ω) n (j-1))+f (cell (fun i => C i ω) n j)) := by
    simp only [D,idx,Sum.elim_inl,Sum.elim_inr,cell_id (fun i => C i ω) n,padded.1]
  simp_rw [actual] at h
  have ia := site_int μ C hm f n (j-1)
  have ib := site_int μ C hm f n j
  have ic := site_int μ C hm f (n+1) j
  have iab : Integrable (fun ω => f (cell (fun i => C i ω) n (j-1)) +
      f (cell (fun i => C i ω) n j)) μ := ia.add ib
  rw [integral_sub (ic.const_mul 2) (iab.const_mul r),integral_const_mul,
    integral_const_mul, integral_add ia ib,sub_nonneg] at h
  exact h

noncomputable def total (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), site μ C f n j

theorem recurrence {p r : ℝ} (hp : 0≤p) (hp' : p≤1) (hm : ∀ i, Measurable (C i))
    (hi : iIndepFun C μ) (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (f : ℕ → ℝ) (zero : f 0=0) (pair : ∀ a b, r*(f a+f b) ≤
      2*(p*f (combine true a b)+(1-p)*f (combine false a b))) (n : ℕ) :
    r*total μ C f n ≤ total μ C f (n+1) := by
  have ineq := sum_le_sum (s:=range (n+2)) fun (j : ℕ) _ => one_site μ C hp hp' hm hi law f pair n (j:ℤ)
  rw [← mul_sum,← mul_sum,sum_add_distrib] at ineq
  have left : (∑ j ∈ range (n+2),site μ C f n ((j:ℤ)-1)) = total μ C f n := by
    rw [sum_range_succ']
    have h0 : site μ C f n (-1) = 0 := by simp [site,cell_neg _ _ _ (by decide : (-1:ℤ)<0),zero]
    simp [total,h0]
  have right : (∑ j ∈ range (n+2),site μ C f n j) = total μ C f n := by
    rw [sum_range_succ]
    have h0 : site μ C f n (↑(n+1):ℤ) = 0 := by
      simp only [site,cell_above _ n _ (by omega : (n:ℤ)< ↑(n+1)),zero,integral_zero]
    rw [h0,add_zero]
    rfl
  rw [left,right] at ineq
  change r*(_+_) ≤ 2*total μ C f (n+1) at ineq
  linarith


noncomputable def growth (p : ℝ) := if p<1/2 then rate p else 2

theorem growth_gt_one {p : ℝ} (h : critical < p) : 1 < growth p := by
  by_cases hh : p<1/2
  · simpa only [growth,if_pos hh] using rate_gt_one h hh
  · norm_num [growth,hh]

private theorem cast_difference (a b : ℕ) : ((combine false a b : ℕ):ℝ) = |(a:ℝ)-b| := by
  change (Nat.dist a b : ℝ) = _
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

noncomputable def rowFourth (c : ℕ × ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), (cell c n j:ℝ)^4

private theorem row_integrable (hm : ∀ i, Measurable (C i)) (n : ℕ) :
    Integrable (fun ω => rowFourth (fun i => C i ω) n) μ :=
  row_test μ C hm n (fun x => ∑ j ∈ range (n+1), (x j:ℝ)^4)

/-- Expected sum of fourth powers in row n, from the unit seed and independent Bernoulli coins. -/
theorem expected_row {p : ℝ} (h : critical < p) (hp' : p ≤ 1) (hm : ∀ i, Measurable (C i))
    (hi : iIndepFun C μ) (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    growth p ^ n ≤ ∫ ω, rowFourth (fun i => C i ω) n ∂μ := by
  have hnon : 0 ≤ p := by
    unfold critical at h
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg 10]
  let f (x : ℕ) := (x:ℝ)^4
  have pair (a b : ℕ) : growth p*(f a+f b) ≤ 2*(p*f (combine true a b)+(1-p)*f (combine false a b)) := by
    simp only [f,cast_difference,show combine true a b=a+b by rfl,Nat.cast_add]
    by_cases hh : p<1/2
    · simpa only [growth,if_pos hh,update] using low_pair hnon hh (a:ℝ) (b:ℝ)
    · simpa only [growth,if_neg hh,update] using high_pair (le_of_not_gt hh) (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have iden (k : ℕ) : (∫ ω, rowFourth (fun i => C i ω) k ∂μ) = total μ C f k := by
    exact integral_finsetSum _ (fun j _ => site_int μ C hm f k j)
  rw [iden]
  induction n with
  | zero => simp [total,site,cell,row,f]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by linarith [growth_gt_one h])).trans
      (recurrence μ C hnon hp' hm hi law f (by simp [f]) pair n)

noncomputable def prefixFourth (c : ℕ × ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, rowFourth c n) / ((N:ℝ)*(N+1)/2)

/-- The expected fourth power of a uniformly sampled site in the first N rows diverges. -/
theorem expected_prefix_diverges {p : ℝ} (h : critical < p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => ∫ ω, prefixFourth (fun i => C i ω) N ∂μ) atTop atTop := by
  let r := growth p
  have hgain : 1 < r := growth_gt_one h
  let S := fun n : ℕ => ∫ ω, rowFourth (fun i => C i ω) n ∂μ
  have hS (n : ℕ) : r^n ≤ S n := expected_row μ C h hp' hm hi law n
  have hint (N : ℕ) : (∫ ω, prefixFourth (fun i => C i ω) N ∂μ) =
       (∑ n ∈ range N, S n)/((N:ℝ)*(N+1)/2) := by
    simp only [prefixFourth,integral_div,integral_finsetSum _ (fun n _ => row_integrable μ C hm n),S]
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 3 hgain).eventually_lt_const
    (by norm_num : (0:ℝ)<1/12)
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max k 2+1)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hsmall := (div_lt_div_iff₀ (pow_pos (by linarith : 0 < r) _) (by norm_num : (0:ℝ)<12)).mp
    (hk n (by omega))
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, S j := Finset.sum_nonneg fun j _ =>
    (pow_nonneg (by linarith : 0 ≤ r) j).trans (hS j)
  rw [hint,Finset.sum_range_succ]
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  have hden : ((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1+1)/2) ≤ 6*(n:ℝ)^3 := by
    have hquad : (n:ℝ)^2 ≥ 2*n := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (sub_nonneg.mpr hn)]
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn)]
  nlinarith only [hden,hsmall,hS n,hsum]

#print axioms expected_row
#print axioms expected_prefix_diverges
end PascalFourthRows

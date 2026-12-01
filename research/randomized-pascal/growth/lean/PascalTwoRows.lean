import PascalFourthRows
import PascalTwoStep

namespace PascalTwoRows
open MeasureTheory ProbabilityTheory Finset Filter PascalFlux PascalExpectation
open OMA.S_mo_479618 PascalFourthRows PascalTwoStep
open OMA.R_mo_479618_R1 (sum_three past_future_nonneg)

private theorem heads (a b : ℕ) : ((combine true a b:ℕ):ℝ)=(a:ℝ)+b := by simp [combine]
private theorem tails (a b : ℕ) : ((combine false a b:ℕ):ℝ)=|(a:ℝ)-b| := by
  change (Nat.dist a b:ℝ)=_
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private def grandchild (a b c : ℕ) (v : Fin 3 → Bool) :=
  combine (v 2) (combine (v 0) a b) (combine (v 1) b c)

private theorem cube (p : ℝ) (a b c : ℕ) (t : ℝ) :
    (∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p)*((grandchild a b c v:ℝ)^4-t)) =
    grand p (1-p) a b c-t := by
  rw [sum_three]
  have vh (u v : Bool) : Matrix.vecHead ![u,v] = u := rfl
  have endbit (u v w : Bool) : ![u,v,w] (2:Fin 3) = w := rfl
  norm_num [endbit,Fin.prod_univ_three,grandchild,heads,tails,grand,last,vh,PascalFourthMoment.abs_pow_four]
  ring

private noncomputable def weight (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℝ :=
  parent (cell c n (j-2)) (cell c n (j-1)) (cell c n j)/100000

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool)

/-- Pass the three-coin update through the finite history of its three parents. -/
theorem local_bound {p G : ℝ} (hp : 0≤p) (hp' : p≤1) (hm : ∀ i, Measurable (C i))
    (hi : iIndepFun C μ) (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (bound : ∀ a b c : ℕ, G*(parent a b c/100000) ≤ grand p (1-p) a b c) (n : ℕ) (j : ℤ) :
    G*(∫ ω, weight (fun i => C i ω) n j ∂μ) ≤
      ∫ ω, (cell (fun i => C i ω) (n+2) j:ℝ)^4 ∂μ := by
  let fresh : Fin 3 → ℕ × ℕ := ![(n+1,(j-1).natAbs),(n+1,j.natAbs),(n+2,j.natAbs)]
  let idx : Hist n ⊕ Fin 3 → ℕ × ℕ := Sum.elim loc fresh
  have diff : (j-1).natAbs ≠ j.natAbs := by omega
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    · have hh := congrArg Prod.fst e
      fin_cases b <;> simp [idx,fresh,loc] at hh <;> omega
    · have hh := congrArg Prod.fst e
      fin_cases a <;> simp [idx,fresh,loc] at hh <;> omega
    · fin_cases a <;> fin_cases b <;> first | rfl | (simp [idx,fresh,diff,Ne.symm diff] at e)
  let D (x : Hist n → Bool) (v : Fin 3 → Bool) :=
    let a := cell (extend x) n (j-2)
    let b := cell (extend x) n (j-1)
    let c := cell (extend x) n j
    (grandchild a b c v:ℝ)^4-G*(parent a b c/100000)
  have avg (x : Hist n → Bool) : 0≤ ∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p)*D x v := by
    dsimp only [D]
    rw [cube,sub_nonneg]
    exact bound _ _ _
  have h := past_future_nonneg μ p hp hp' (fun i => C (idx i)) (fun _ => hm _)
    (hi.precomp inj) (fun _ => law _) D avg
  have obs (ω : Ω) : D (fun i => C (idx (.inl i)) ω) (fun i => C (idx (.inr i)) ω) =
      (cell (fun i => C i ω) (n+2) j:ℝ)^4-G*weight (fun i => C i ω) n j := by
    simp only [D,weight,grandchild,idx,Sum.elim_inl,Sum.elim_inr,cell_id (fun i => C i ω) n,
      padded.1 _ (n+1),padded.1 _ n,show j-1-1=j-2 by ring]
    rfl
  simp_rw [obs] at h
  have ic : Integrable (fun ω => (cell (fun i => C i ω) (n+2) j:ℝ)^4) μ :=
    row_test μ C hm (n+2) (fun x => (x j:ℝ)^4)
  have iw : Integrable (fun ω => weight (fun i => C i ω) n j) μ :=
    row_test μ C hm n (fun x => parent (x (j-2)) (x (j-1)) (x j)/100000)
  rwa [integral_sub ic (iw.const_mul G),integral_const_mul,sub_nonneg] at h


private theorem weight_sum (c : ℕ × ℕ → Bool) (n : ℕ) :
    ∑ j ∈ range (n+3), weight c n j = rowFourth c n := by
  let E (j : ℤ) := (cell c n j:ℝ)^4
  let M (m k : ℕ) := ∑ j ∈ range m, E ((j:ℤ)-k)
  have left (m k : ℕ) : M (m+1) (k+1)=M m k := by
    unfold M
    rw [sum_range_succ']
    have hz : E (0-(↑(k+1):ℤ))=0 := by
      dsimp [E]; rw [cell_neg _ _ _ (by omega)]; norm_num
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub] at hz ⊢
    rw [hz,add_zero]
  have right (m : ℕ) (h : n < m) : M (m+1) 0=M m 0 := by
    unfold M
    rw [sum_range_succ]
    simp [E,cell_above _ _ _ (show (n:ℤ) < m by exact_mod_cast h)]
  have h0 : M (n+3) 0=M (n+1) 0 := (right (n+2) (by omega)).trans (right (n+1) (by omega))
  have h1 : M (n+3) 1=M (n+1) 0 := (left (n+2) 0).trans (right (n+1) (by omega))
  have h2 : M (n+3) 2=M (n+1) 0 := (left (n+2) 1).trans (left (n+1) 0)
  have hrow : M (n+1) 0=rowFourth c n := by simp [M,E,rowFourth]
  unfold weight parent
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  change (24348*M (n+3) 2+51304*M (n+3) 1+24348*(∑ j ∈ range (n+3),E j))/100000 = _
  have hr : (∑ j ∈ range (n+3), E j)=M (n+3) 0 := by simp [M]
  rw [hr,h0,h1,h2,hrow]
  ring

theorem expected_step {p G : ℝ} (hp : 0≤p) (hp' : p≤1) (hm : ∀ i, Measurable (C i))
    (hi : iIndepFun C μ) (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (bound : ∀ a b c : ℕ, G*(parent a b c/100000) ≤ grand p (1-p) a b c) (n : ℕ) :
    G*(∫ ω, rowFourth (fun i => C i ω) n ∂μ) ≤
      ∫ ω, rowFourth (fun i => C i ω) (n+2) ∂μ := by
  have h := sum_le_sum (s:=range (n+3)) fun (j : ℕ) _ => local_bound μ C hp hp' hm hi law bound n j
  have iw (j : ℕ) : Integrable (fun ω => weight (fun i => C i ω) n j) μ :=
    row_test μ C hm n (fun x => parent (x (j-2)) (x (j-1)) (x j)/100000)
  have ic (j : ℕ) : Integrable (fun ω => (cell (fun i => C i ω) (n+2) j:ℝ)^4) μ :=
    row_test μ C hm (n+2) (fun x => (x j:ℝ)^4)
  rw [← mul_sum,← integral_finsetSum _ (fun j _ => iw j),← integral_finsetSum _ (fun j _ => ic j)] at h
  simpa only [weight_sum,rowFourth] using h


/-- A gain every two rows suffices for exponential growth along the even rows. -/
theorem expected_even {p G : ℝ} (hp : 0≤p) (hp' : p≤1) (hg : 1<G)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (bound : ∀ a b c : ℕ, G*(parent a b c/100000) ≤ grand p (1-p) a b c) (k : ℕ) :
    G^k ≤ ∫ ω, rowFourth (fun i => C i ω) (2*k) ∂μ := by
  induction k with
  | zero => simp [rowFourth,cell,row]
  | succ k ih =>
    rw [pow_succ',Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
      (expected_step μ C hp hp' hm hi law bound (2*k))

private theorem prefix_of_gain {p G : ℝ} (hp : 0≤p) (hp' : p≤1) (hg : 1<G)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (bound : ∀ a b c : ℕ, G*(parent a b c/100000) ≤ grand p (1-p) a b c) :
    Tendsto (fun N => ∫ ω, prefixFourth (fun i => C i ω) N ∂μ) atTop atTop := by
  let S := fun n : ℕ => ∫ ω, rowFourth (fun i => C i ω) n ∂μ
  have hS (n : ℕ) : 0 ≤ S n :=
    integral_nonneg (fun _ => sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  have hint (N : ℕ) : (∫ ω, prefixFourth (fun i => C i ω) N ∂μ) =
      (∑ n ∈ range N, S n)/((N:ℝ)*(N+1)/2) := by
    have ir (n : ℕ) : Integrable (fun ω => rowFourth (fun i => C i ω) n) μ :=
      row_test μ C hm n (fun x => ∑ j ∈ range (n+1), (x j:ℝ)^4)
    simp only [prefixFourth,integral_div,integral_finsetSum _ (fun n _ => ir n),S]
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 3 hg).eventually_lt_const (by norm_num : (0:ℝ)<1/48))
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*max k 2+1)] with N hN
  let n := (N-1)/2
  have hn : k≤n := by dsimp [n]; omega
  have hN1 : (N:ℝ) ≤ 3*n := by exact_mod_cast (by dsimp [n]; omega : N ≤ 3*n)
  have hN2 : (N:ℝ)+1 ≤ 4*n := by exact_mod_cast (by dsimp [n]; omega : N+1 ≤ 4*n)
  have hden : (N:ℝ)*((N:ℝ)*(N+1)/2) ≤ (3*n)*(3*n*(4*n)/2 : ℝ) := by gcongr
  have hsmall := (div_lt_div_iff₀ (pow_pos (by linarith : 0<G) _) (by norm_num : (0:ℝ)<48)).mp (hk n hn)
  have hrow : G^n ≤ S (2*n) := expected_even μ C hp hp' hg hm hi law bound n
  have hsum : S (2*n) ≤ ∑ j ∈ range N, S j :=
    single_le_sum (fun j _ => hS j) (mem_range.mpr (by dsimp [n]; omega))
  have hpos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  rw [hint]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hden,hsmall,hrow,hsum,pow_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) 3]

/-- Expected fourth moments diverge throughout the interval p ≥ q*(10000/10001)^(1/3),
including its algebraic lower endpoint. The inequality on p is given without fractional powers. -/
theorem expected_prefix {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (hcrit : 1 ≤ (10001/10000)*(p/q)^3) (hm : ∀ i, Measurable (C i))
    (hi : iIndepFun C μ) (law : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => ∫ ω, prefixFourth (fun i => C i ω) N ∂μ) atTop atTop := by
  by_cases high : 21/200 < p
  · apply PascalFourthRows.expected_prefix_diverges μ C _ hp' hm hi law
    unfold PascalFourthMoment.critical
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg 10]
  by_cases low : p < q
  · have pos : 0 < p := by
      by_contra! hn
      have h0 := le_antisymm hn hp
      norm_num [h0] at hcrit
    apply prefix_of_gain μ C hp hp' (below_strict pos low hcrit) hm hi law
    intro a b c
    exact below_gain hp low.le (Nat.cast_nonneg a) (Nat.cast_nonneg b) (Nat.cast_nonneg c)
  · apply prefix_of_gain μ C hp hp' (by norm_num : (1:ℝ)<10001/10000) hm hi law
    intro a b c
    exact two_step_gain (le_of_not_gt low) (le_of_not_gt high)
      (Nat.cast_nonneg a) (Nat.cast_nonneg b) (Nat.cast_nonneg c)

#print axioms expected_step
#print axioms expected_even
#print axioms expected_prefix
end PascalTwoRows

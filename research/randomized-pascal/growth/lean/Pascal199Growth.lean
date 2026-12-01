import Pascal199Rows

namespace Pascal199Growth
open Pascal199Observable Pascal199Bias Pascal199Rows PascalFlux OMA.S_mo_479618
open MeasureTheory ProbabilityTheory Filter

private theorem affine_abs (a b c : ℤ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |a*x+b*y+c*z| ≤ (|a|:ℤ)*x+(|b|:ℤ)*y+(|c|:ℤ)*z := by
  have h₁ := abs_add_le ((a:ℝ)*x) ((b:ℝ)*y)
  have h₂ := abs_add_le ((a:ℝ)*x+b*y) ((c:ℝ)*z)
  simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz] at h₁ h₂
  push_cast
  linarith

private theorem two_terms (a b c w : ℤ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (w:ℝ)*|a*x+b*y+c*z| + (w:ℝ)*|c*x+b*y+a*z| ≤
      ((|w| *(|a| + |c|):ℤ):ℝ)*(x+z) + ((2*|w| *|b|:ℤ):ℝ)*y := by
  have h := add_le_add (affine_abs a b c x y z hx hy hz) (affine_abs c b a x y z hx hy hz)
  have hs := mul_le_mul_of_nonneg_left h (abs_nonneg (w:ℝ))
  have hw := mul_le_mul_of_nonneg_right (le_abs_self (w:ℝ)) (add_nonneg
    (abs_nonneg ((a:ℝ)*x+b*y+c*z)) (abs_nonneg ((c:ℝ)*x+b*y+a*z)))
  push_cast at *
  linarith only [hs,hw]

def ends (l : List Feature) := (l.map fun (a,_,c,w,_) => |w| *(|a| + |c|)).sum
def middle (l : List Feature) := (l.map fun (_,b,_,w,_) => 2*|w| *|b|).sum

theorem pointwise (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    observable false x y z ≤ 933277*(x+z)+1277840*y := by
  have bound (l : List Feature) :
      (l.map fun (a,b,c,w,_) => (w:ℝ)*|a*x+b*y+c*z|+(w:ℝ)*|c*x+b*y+a*z|).sum ≤
        (ends l:ℝ)*(x+z)+(middle l:ℝ)*y := by
    induction l with
    | nil => simp [ends,middle]
    | cons h l ih =>
      obtain ⟨a,b,c,w,f⟩ := h
      have he : ends ((a,b,c,w,f)::l) = |w| *(|a| + |c|)+ends l := rfl
      have hm : middle ((a,b,c,w,f)::l) = 2*|w| *|b|+middle l := rfl
      simp only [List.map_cons,List.sum_cons,he,hm,Int.cast_add,add_mul]
      linarith only [two_terms a b c w x y z hx hy hz,ih]
  have he : ends features = 910519 := by decide +kernel
  have hm : middle features = 1277840 := by decide +kernel
  have h := bound features
  rw [he,hm] at h
  simp only [observable,Bool.false_eq_true,if_false]
  push_cast at h
  linarith

theorem mass_upper (c : ℕ × ℕ → Bool) (n : ℕ) :
    energy c n ≤ 3144394*((row c n).sum : ℝ) := by
  have hs (k : ℕ) (hk : k+n<n+3) : (∑ j ∈ Finset.range (n+3), (cell c n ((j:ℤ)-k):ℝ)) = (row c n).sum := by
    exact_mod_cast padded.2 c n k (n+3) hk
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero] at h0 h1 h2
  have h := Finset.sum_le_sum (s:=Finset.range (n+3)) fun (j:ℕ) _ =>
    pointwise (cell c n ((j:ℤ)-2)) (cell c n ((j:ℤ)-1)) (cell c n j) (by positivity) (by positivity) (by positivity)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,h0,h1,h2] at h
  change (∑ j ∈ Finset.range (n+3), observable false _ _ _) ≤ _
  linarith

theorem seed (c : ℕ × ℕ → Bool) : energy c 0 = 1999998 := by
  norm_num [energy,E,triple,Finset.sum_range_succ,cell,row,observable,features]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

noncomputable def mass (n : ℕ) := ∫ ω, ((row (fun i => C i ω) n).sum:ℝ) ∂μ

theorem mass_growth (hc : Controls) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (1999998/3144394:ℝ)*(10001/10000:ℝ)^n ≤ mass μ C n := by
  have he (k : ℕ) : 1999998*(10001/10000:ℝ)^k ≤ expectedEnergy μ C k := by
    induction k with
    | zero => simp [expectedEnergy,seed]
    | succ k ih =>
      rw [pow_succ]
      have h' := energy_rec μ p C hc hp hp' hm hi h k
      linarith only [h',mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 10001/10000)]
  have hint : Integrable (fun ω => energy (fun i => C i ω) n) μ :=
    integrable_finsetSum _ (fun (j : ℕ) _ => (test μ C hm n j).1)
  have hb := integral_mono hint ((PascalFinish.mass_test μ C hm n).const_mul 3144394)
    (fun ω => mass_upper (fun i => C i ω) n)
  rw [integral_const_mul] at hb
  change expectedEnergy μ C n ≤ 3144394*mass μ C n at hb
  linarith only [hb,he n]

theorem eventual_linear (hc : Controls) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ ∫ ω, mean (fun i => C i ω) N ∂μ := by
  let r : ℝ := 10001/10000
  have hr : 1 < r := by norm_num [r]
  let S (n : ℕ) := ∫ ω, ((row (fun i => C i ω) n).sum : ℝ) ∂μ
  have hmS (n : ℕ) : r^n ≤ 2*S n := by
    have hb := mass_growth μ p C hc hp hp' hm hi h n
    change (1999998/3144394:ℝ)*r^n ≤ S n at hb
    have hn : 0 ≤ r^n := pow_nonneg (by linarith) _
    linarith
  have hmean (N : ℕ) : (∫ ω, mean (fun i => C i ω) N ∂μ) = (∑ n ∈ Finset.range N, S n)/((N:ℝ)*(N+1)/2) := by
    simp only [mean,integral_div,integral_finsetSum _ (fun n _ => PascalFinish.mass_test μ C hm n),S]
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually_lt_const
    (by norm_num : (0:ℝ)<1/12)
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (max k 2+1)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hsmall := (div_lt_div_iff₀ (pow_pos (by linarith : 0 < r) _) (by norm_num : (0:ℝ)<12)).mp (hk n (by omega))
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, S j :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun _ => Nat.cast_nonneg _))
  rw [hmean,Finset.sum_range_succ]
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  have hden : ((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1+1)/2) ≤ 6*(n:ℝ)^3 := by
    have hn0 : 0 ≤ (n:ℝ) := by positivity
    have hquad : (n:ℝ)^2 ≥ 2*n := by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn)]
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn)]
  nlinarith only [hden,hsmall,hmS n,hsum]

/-- The mean tends to infinity throughout the full certified interval. -/
theorem diverges (hc : Controls) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => ∫ ω, mean (fun i => C i ω) N ∂μ) atTop atTop :=
  tendsto_atTop_mono' atTop (eventual_linear μ p C hc hp hp' hm hi h) tendsto_natCast_atTop_atTop

#print axioms diverges

end Pascal199Growth

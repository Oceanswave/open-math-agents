import AsymptoticExtremalSeparation
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open Real Set Filter Topology OMA.S_oeis_a048820

theorem cost_monotone {b q:ℕ} (bp:0<b) (bq:b≤q):extremalCost b≤extremalCost q:=by
  have L:=log_le_log (by exact_mod_cast bp : 0<(b:ℝ)) (Nat.cast_le.mpr bq)
  have G:=mul_le_mul_of_nonneg_left L golden_coefficient_pos.le
  have zero:0≤goldenCoefficient*log b:=mul_nonneg golden_coefficient_pos.le (log_nonneg (by exact_mod_cast (show 1≤b by omega)))
  have J:=log_le_log (by linarith only [zero] : 0<goldenCoefficient*log b+7) (add_le_add_left G 7)
  have D:=div_le_div_of_nonneg_right J (log_pos (by norm_num : (1:ℝ)<2)).le
  unfold extremalCost
  linarith only [D,G]

theorem golden_nonreduced {x:ℝ} (sep:Separated x) {p:ℤ} {q:ℕ} (qp:0<q)
    (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)) :
    1≤extremalCost q*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have P:0<(p:ℝ):=(div_pos_iff_of_pos_right Q).mp (lt_trans (by norm_num : (0:ℝ)<5/12) win.1)
  have Pq:(p:ℝ)<q:=(div_lt_one Q).mp (win.2.trans (by norm_num))
  have pn:0<p:=by exact_mod_cast P
  let k:=p.toNat
  let d:=k.gcd q
  let a:=k/d
  let b:=q/d
  have K:(k:ℤ)=p:=Int.toNat_of_nonneg pn.le
  have Kr:(k:ℝ)=(p:ℝ):=by exact_mod_cast K
  have D:0<d:=Nat.gcd_pos_of_pos_right _ qp
  have A:a*d=k:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have B:b*d=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have bp:0<b:=by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,zero_mul] at B
    exact qp.ne' B.symm
  have ap:0<a:=by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,zero_mul] at A
    rw [←A,Nat.cast_zero] at Kr
    linarith only [Kr,P]
  have ab:a<b:=by
    apply (Nat.mul_lt_mul_right D).mp
    rw [A,B]
    exact_mod_cast (Kr.trans_lt Pq)
  have co:a.Coprime b:=Nat.coprime_div_gcd_div_gcd D
  have same:(a:ℝ)/b=(p:ℝ)/q:=by
    rw [←Kr,←A,←B]
    push_cast
    field_simp [show (d:ℝ)≠0 by exact_mod_cast D.ne',show (b:ℝ)≠0 by exact_mod_cast bp.ne']
  have result:=golden_separation sep ap ab co (same.symm ▸ win)
  rw [same] at result
  have bq:b≤q:=Nat.div_le_self _ _
  have costnon:0≤extremalCost b:=by
    have h:=golden_age_cost b bp
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (fibonacciAge b)]
  have sq:(b:ℝ)^2≤(q:ℝ)^2:=pow_le_pow_left₀ (by positivity) (by exact_mod_cast bq) 2
  exact result.trans (mul_le_mul_of_nonneg_right (mul_le_mul (cost_monotone bp bq) sq (sq_nonneg _) ((costnon.trans (cost_monotone bp bq)))) (abs_nonneg _))

theorem global_extremal_gap {x:ℝ} (win:x∈Ioo (5/12:ℝ) (3/7)) (sep:Separated x)
    {C:ℝ} (above:goldenCoefficient<C):
    ∀ᶠ q:ℕ in atTop,∀ p:ℤ,1≤C*log q*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  let δ:=min (x-5/12) (3/7-x)
  have dp:0<δ:=lt_min (sub_pos.mpr win.1) (sub_pos.mpr win.2)
  have L:Tendsto (fun q:ℕ=>log (q:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have CL: Tendsto (fun q:ℕ=>C*log q) atTop atTop:=L.const_mul_atTop (golden_coefficient_pos.trans above)
  filter_upwards [cost_asymptotic.eventually_lt_const above,eventually_gt_atTop 1,CL.eventually_ge_atTop (1/δ)] with q small qp high
  intro p
  have Q:0<q:=by omega
  have q1:(1:ℝ)≤(q:ℝ)^2:=one_le_pow₀ (by exact_mod_cast qp.le) 
  have logp:0<log (q:ℝ):=log_pos (by exact_mod_cast qp)
  by_cases inside:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)
  · exact (golden_nonreduced sep Q inside).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_lt_iff₀ logp).mp small).le (sq_nonneg _)) (abs_nonneg _))
  · have away:δ≤|x-(p:ℝ)/q|:=by
      by_cases h:(p:ℝ)/q≤5/12
      · exact (min_le_left _ _).trans ((sub_le_sub_left h x).trans (le_abs_self _))
      · have r:(3/7:ℝ)≤(p:ℝ)/q:=le_of_not_gt (fun lt=>inside ⟨lt_of_not_ge h,lt⟩)
        exact (min_le_right _ _).trans ((sub_le_sub_right r x).trans (by rw [abs_sub_comm];exact le_abs_self _))
    have non:0≤C*log q:=mul_nonneg (golden_coefficient_pos.trans above).le logp.le
    have base:1≤C*log q*δ:=(div_le_iff₀ dp).mp high
    calc
      1 ≤ C*log q*δ := base
      _ ≤ C*log q*|x-(p:ℝ)/q| := mul_le_mul_of_nonneg_left away non
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right non q1) (abs_nonneg _)

theorem global_fixed_extrema {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      (∀x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u) ∧
      ∀ C:ℝ,goldenCoefficient<C → ∀ᶠ q:ℕ in atTop,∀p:ℤ,
        1≤C*log q*(q:ℝ)^2*|l-(p:ℝ)/q| ∧ 1≤C*log q*(q:ℝ)^2*|u-(p:ℝ)/q|:=by
  obtain ⟨l,u,hl,hu,fl,fu,sl,su,ex⟩:=extrema_fibonacci_separation hf
  refine ⟨l,u,hl,hu,fl,fu,ex,fun C H=>?_⟩
  filter_upwards [global_extremal_gap hl sl H,global_extremal_gap hu su H] with q a b
  exact fun p=>⟨a p,b p⟩
#print axioms cost_asymptotic
#print axioms golden_nonreduced
#print axioms global_fixed_extrema
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

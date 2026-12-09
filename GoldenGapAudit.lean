import GlobalGoldenSeparation
open MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open Real Set OMA.S_oeis_a048820

theorem comparison_with_theorem_three :
    goldenCoefficient < 2*(2*log goldenRatio/log 2-1)/log 2:=by
  let u:=log goldenRatio
  let v:=log (2:ℝ)
  have U:0<u:=log_pos one_lt_goldenRatio
  have V:0<v:=log_pos (by norm_num)
  have S:(2:ℝ)<goldenRatio^2:=by rw [goldenRatio_sq];linarith only [one_lt_goldenRatio]
  have E:=log_lt_log (by norm_num : (0:ℝ)<2) S
  rw [log_pow] at E
  have P:0<(2*u-v)^2:=sq_pos_of_pos (by dsimp [u,v];push_cast at E;linarith only [E])
  change 2/v-1/u<2*(2*u/v-1)/v
  field_simp [U,V]
  nlinarith only [P]

theorem explicit_gap_all {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (sep:Separated x) {q:ℕ} (big:10≤q) (p:ℤ):
    1≤extremalCost q*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  by_cases h:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)
  · exact golden_nonreduced sep (by omega) h
  obtain ⟨l,r⟩:=mem_cell.mp (lower_seed hf half fx)
  norm_num [MinkowskiSeparation.CenterGrowth.Located] at l r
  have away:1/1000≤|x-(p:ℝ)/q|:=by
    by_cases left:(p:ℝ)/q≤5/12
    · exact (show 1/1000≤x-(p:ℝ)/q by linarith only [left,l]).trans (le_abs_self _)
    · have right:(3/7:ℝ)≤(p:ℝ)/q:=le_of_not_gt (fun rt=>h ⟨lt_of_not_ge left,rt⟩)
      rw [abs_sub_comm]
      exact (show 1/1000≤(p:ℝ)/q-x by linarith only [right,r]).trans (le_abs_self _)
  have G:0≤goldenCoefficient*log q:=mul_nonneg golden_coefficient_pos.le
    (log_nonneg (by exact_mod_cast (show 1≤q by omega)))
  have L:=log_nonneg (show 1≤goldenCoefficient*log q+7 by linarith only [G])
  have R:=div_nonneg L (log_pos (by norm_num : (1:ℝ)<2)).le
  have cost:13≤extremalCost q:=by unfold extremalCost;linarith only [G,R]
  have sq:(100:ℝ)≤(q:ℝ)^2:=by
    exact_mod_cast (show 10^2≤q^2 from Nat.pow_le_pow_left big _)
  have H:=mul_le_mul (mul_le_mul cost sq (by norm_num) (by linarith only [cost])) away (by norm_num) (by positivity : 0≤extremalCost q*(q:ℝ)^2)
  linarith only [H]

theorem sharp_extremal_cost {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      (∀x∈Ioo (0:ℝ) (1/2),f x=x → l≤x ∧ x≤u) ∧
      ∀q:ℕ,10≤q → ∀p:ℤ,1≤extremalCost q*(q:ℝ)^2*|l-(p:ℝ)/q| ∧
                         1≤extremalCost q*(q:ℝ)^2*|u-(p:ℝ)/q|:=by
  obtain ⟨l,u,hl,hu,fl,fu,sl,su,ex⟩:=extrema_fibonacci_separation hf
  refine ⟨l,u,hl,hu,fl,fu,?_,?_⟩
  · intro x hx H
    obtain ⟨a,b⟩:=mem_cell.mp (lower_seed hf hx H)
    norm_num [MinkowskiSeparation.CenterGrowth.Located] at a b
    exact ex x ⟨by linarith only [a],by linarith only [b]⟩ H
  intro q qbig p
  exact ⟨explicit_gap_all hf ⟨lt_trans (by norm_num) hl.1,hl.2.trans (by norm_num)⟩ fl sl qbig p,
    explicit_gap_all hf ⟨lt_trans (by norm_num) hu.1,hu.2.trans (by norm_num)⟩ fu su qbig p⟩
#print axioms sharp_extremal_cost
#print axioms cost_asymptotic
#print axioms global_fixed_extrema
#print axioms comparison_with_theorem_three
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

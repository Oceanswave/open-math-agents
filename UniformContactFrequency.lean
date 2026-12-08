import BinaryBlockAverages
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set Filter OMA.S_oeis_a048820
open scoped Topology
noncomputable section

theorem trace_slope_interval:1/6 < traceSlope ∧ traceSlope<1/5:=by
  simpa [low,high,stage] using trace_slope_strict 0

theorem uniform_contact_frequency_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x) {ε:ℝ} (ep:0<ε):
    ∃N:ℕ,∀l≥N,∀p:ℕ,|(subcounts (zeroPrefix (bit x)) p l:ℝ)/(l:ℝ)-traceSlope|<ε:=by
  obtain ⟨h,hs⟩:=exists_nat_gt (2/ε)
  have hr:0<(h:ℝ):=(div_pos (by norm_num) ep).trans hs
  have hp:0<h:=by exact_mod_cast hr
  obtain ⟨T,rounded⟩:=fixed_slope_factor_counts_interior hf c h
  have small:∀p≥T,∀r≤h,|blockError (bit x) traceSlope p r|≤1:=by
    intro p pt r rb
    by_cases z:r=0
    · simp [z,blockError,subcounts]
    · exact unit_error_if_round (rounded p pt r (by omega) rb)
  obtain ⟨N,ns⟩:=exists_nat_gt (2*((T:ℝ)+1)/ε)
  refine ⟨max (max T N) 1,?_⟩
  intro l fit p
  have lt_:T≤l:=by omega
  have lp:0<(l:ℝ):=by exact_mod_cast (by omega : 0<l)
  have nr:(N:ℝ)≤l:=by exact_mod_cast (by omega : N≤l)
  obtain ⟨a,b⟩:=trace_slope_interval
  have bound:=long_block_bound (by linarith only [a] : 0≤traceSlope) (by linarith only [b] : traceSlope≤1) hp small p l lt_
  have lh:1/(h:ℝ)<ε/2:=by
    have g:=(div_lt_iff₀ ep).mp hs
    apply (div_lt_iff₀ hr).mpr;linarith only [g]
  have tail:(T:ℝ)+1<(l:ℝ)*(ε/2):=by
    have g:=(div_lt_iff₀ ep).mp (ns.trans_le nr)
    linarith only [g]
  have local_:(l:ℝ)/h<(l:ℝ)*(ε/2):=by simpa only [←div_eq_mul_one_div] using mul_lt_mul_of_pos_left lh lp
  have total:|blockError (bit x) traceSlope p l|<ε*l:=by linarith only [local_,tail,bound]
  rw [show (subcounts (zeroPrefix (bit x)) p l:ℝ)/(l:ℝ)-traceSlope=blockError (bit x) traceSlope p l/l by
    unfold blockError;rw [sub_div,mul_div_cancel_left₀ _ lp.ne'],abs_div,abs_of_pos lp]
  exact (div_lt_iff₀ lp).mpr total

theorem uniform_contact_frequency {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x) {ε:ℝ} (ep:0<ε):
    ∃N:ℕ,∀l≥N,∀p:ℕ,|(subcounts (zeroPrefix (bit x)) p l:ℝ)/(l:ℝ)-traceSlope|<ε:=
  uniform_contact_frequency_interior hf (lower_peak hf half fx peak) ep

theorem contact_prefix_frequency {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x):
    Tendsto (fun l:ℕ=>(zeroPrefix (bit x) l:ℝ)/l) atTop (𝓝 traceSlope):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨N,cut⟩:=uniform_contact_frequency hf half fx peak ep
  exact ⟨N,fun l h=>by simpa [Real.dist_eq,subcounts,zeroPrefix] using cut l h 0⟩

#print axioms later_trace_choices
#print axioms trace_slope_irrational
#print axioms trace_slope_unique
#print axioms fixed_slope_factor_counts
#print axioms uniform_contact_frequency
#print axioms contact_prefix_frequency
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


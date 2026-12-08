import MechanicalWindowObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set OMA.S_oeis_a048820
noncomputable section

theorem necessary_cutoff_growth {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃C:ℕ,∀T L:ℕ,shortCounts traceSlope (zeroPrefix (fun p=>bit x (T+p))) L →
      L ≤ 400*(T+C+3):=by
  obtain ⟨C,ban⟩:=badly_approximable_windows c.unit.1 (c.bad hf)
  have ⟨l,u⟩:=trace_slope_interval
  refine ⟨C,?_⟩
  intro T L legal
  by_contra! large
  apply ban T traceSlope trace_slope_irrational (by linarith) (by linarith)
  intro j r rp fit
  have hit:=legal j r rp (by omega)
  rwa [shifted_zero_counts] at hit

theorem finite_occurrence_factors {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃C:ℕ,∀T:ℕ,∃j r K:ℕ,0 < r ∧ j+r ≤ 400*(T+C+3) ∧
      ∀p≥K,block (bit x) p r≠block (bit x) (T+j) r:=by
  obtain ⟨C,ban⟩:=badly_approximable_windows c.unit.1 (c.bad hf)
  have ⟨l,u⟩:=trace_slope_interval
  refine ⟨C,?_⟩
  intro T
  have bad:=ban T traceSlope trace_slope_irrational (by linarith) (by linarith)
  unfold legalWindow at bad
  push Not at bad
  obtain ⟨j,r,rp,fit,miss⟩:=bad
  obtain ⟨K,rounded⟩:=fixed_slope_factor_counts_interior hf c r
  refine ⟨j,r,K,rp,fit,?_⟩
  intro p pk same
  have counts:subcounts (zeroPrefix (bit x)) p r=subcounts (zeroPrefix (bit x)) (T+j) r:=by
    rw [←zeros_block,←zeros_block,same]
  have hit:=rounded p pk r rp le_rfl
  have gap:=FareyBracket.ceil_floor_gap trace_slope_irrational rp
  omega

theorem transient_suffix_prefixes {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃C:ℕ,∀T:ℕ,∃K:ℕ,∀p≥K,block (bit x) p (400*(T+C+3))≠block (bit x) T (400*(T+C+3)):=by
  obtain ⟨C,each⟩:=finite_occurrence_factors hf c
  refine ⟨C,?_⟩
  intro T
  obtain ⟨j,r,K,_,fit,absent⟩:=each T
  refine ⟨K,?_⟩
  intro p pk same
  apply absent (p+j) (by omega)
  rw [←block_part _ p _ j r fit,←block_part _ T _ j r fit,same]

#print axioms necessary_cutoff_growth
#print axioms finite_occurrence_factors
#print axioms transient_suffix_prefixes
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


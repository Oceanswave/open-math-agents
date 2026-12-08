import NestedTraceSlope
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set OMA.S_oeis_a048820
noncomputable section

theorem excludes_rationals (q:ℚ):¬(∀i:ℕ,low (stage i) < (q:ℝ) ∧ (q:ℝ) < high (stage i)):=by
  intro h
  let v:=stage q.den
  have law:=(stage_refines q.den).invariants
  have m:0 < v.m:=by change 0 < (stage q.den).m;have:=law.mp;omega
  have n:0 < v.n:=by change 0 < (stage q.den).n;have:=law.np;omega
  have m':0 < (v.m:ℝ):=by exact_mod_cast m
  have n':0 < (v.n:ℝ):=by exact_mod_cast n
  have den:0 < (q.den:ℝ):=by exact_mod_cast q.den_pos
  obtain ⟨low_,high_⟩:=h q.den
  change (v.b:ℝ)/v.n < (q:ℝ) at low_
  change (q:ℝ) < (v.a:ℝ)/v.m at high_
  rw [Rat.cast_def] at low_ high_
  have l:(v.b:ℤ)*q.den < q.num*(v.n:ℤ):=by exact_mod_cast (div_lt_div_iff₀ n' den).mp low_
  have u:q.num*(v.m:ℤ) < v.a*(q.den:ℤ):=by exact_mod_cast (div_lt_div_iff₀ den m').mp high_
  have id:=(record_lattice (p:=q.num) (q:=(q.den:ℤ)) law.det).1
  change ((v.n:ℤ)*q.num-v.b*q.den)*(v.m:ℤ)+(v.a*q.den-(v.m:ℤ)*q.num)*(v.n:ℤ)=q.den at id
  have a:1 ≤ (v.n:ℤ)*q.num-v.b*q.den:=by rw [mul_comm (v.n:ℤ)];omega
  have b:1 ≤ v.a*q.den-(v.m:ℤ)*q.num:=by rw [mul_comm (v.m:ℤ)];omega
  have lm:=mul_le_mul_of_nonneg_right a (Int.natCast_nonneg v.m)
  have ln:=mul_le_mul_of_nonneg_right b (Int.natCast_nonneg v.n)
  have bound:((q.den:ℕ):ℤ) < (v.m:ℤ)+v.n:=by
    exact_mod_cast (show q.den < v.m+v.n by have:=stage_height q.den;change 11+q.den  ≤  v.m+v.n at this;omega)
  linarith only [id,lm,ln,bound]

theorem trace_slope_irrational:Irrational traceSlope:=by
  rintro ⟨q,eq⟩
  exact excludes_rationals q (eq ▸ trace_slope_strict)

theorem trace_slope_unique {α:ℝ} (ins:∀i:ℕ,low (stage i) < α ∧ α < high (stage i)):α=traceSlope:=by
  rcases lt_trichotomy α traceSlope with l|e|g
  · obtain ⟨q,aq,qs⟩:=exists_rat_btwn l
    exact False.elim (excludes_rationals q (fun i=>⟨(ins i).1.trans aq,qs.trans (trace_slope_strict i).2⟩))
  · exact e
  · obtain ⟨q,sq,qa⟩:=exists_rat_btwn g
    exact False.elim (excludes_rationals q (fun i=>⟨(trace_slope_strict i).1.trans sq,qa.trans (ins i).2⟩))

theorem fixed_slope_factor_counts_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x) (h:ℕ):
    ∃T:ℕ,∀p ≥ T,∀r:ℕ,0 < r → r ≤ h →
      subcounts (zeroPrefix (bit x)) p r=⌊(r:ℝ)*traceSlope⌋ ∨
      subcounts (zeroPrefix (bit x)) p r=⌈(r:ℝ)*traceSlope⌉:=by
  obtain ⟨_,_,counts⟩:=all_stage_counts_interior hf c
  obtain ⟨T,_,legal⟩:=counts h traceSlope trace_slope_irrational (trace_slope_inside h)
  refine ⟨T,?_⟩
  intro p hp r pos cap
  have below:r < (stage h).length:=by have:=stage_height h;omega
  have hit:=legal (p-T) r pos below
  rw [shifted_zero_counts,Nat.add_sub_of_le hp] at hit
  have := FareyBracket.ceil_floor_gap trace_slope_irrational pos
  omega

theorem fixed_slope_factor_counts {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x) (h:ℕ):
    ∃T:ℕ,∀p ≥ T,∀r:ℕ,0 < r → r ≤ h →
      subcounts (zeroPrefix (bit x)) p r=⌊(r:ℝ)*traceSlope⌋ ∨
      subcounts (zeroPrefix (bit x)) p r=⌈(r:ℝ)*traceSlope⌉:=
  fixed_slope_factor_counts_interior hf (lower_peak hf half fx peak) h

#print axioms later_trace_choices
#print axioms trace_slope_inside
#print axioms trace_slope_irrational
#print axioms trace_slope_unique
#print axioms fixed_slope_factor_counts
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


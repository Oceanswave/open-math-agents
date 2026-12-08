import TraceDriftBudget
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Filter
noncomputable section

theorem determinant_controls_rates (j:ℕ):
    let v:=stage j
    (v.n:ℝ)*rate v.a v.m≤logDet (stage 0)+9/128 ∧
    (v.m:ℝ)*(-rate v.b v.n)≤logDet (stage 0)+9/128:=by
  let v:=stage j
  obtain ⟨p,n⟩:=selected_rate_signs j
  have np:=mul_nonneg (Nat.cast_nonneg (stage j).n (α:=ℝ)) p.le
  have mp:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (stage j).m (α:=ℝ)) n.le
  have bound:=(determinant_bounds j).2
  change ((stage j).n:ℝ)*rate (stage j).a (stage j).m-((stage j).m:ℝ)*rate (stage j).b (stage j).n≤logDet (stage 0)+9/128 at bound
  constructor <;> linarith only [np,mp,bound]

theorem later_trace_choices (i:ℕ):
    (∃j ≥ i, (stage j).contracting=true) ∧ (∃j ≥ i, (stage j).contracting=false):=by
  let v:=stage i
  let D:=logDet (stage 0)+9/128
  obtain ⟨pp,nn⟩:=selected_rate_signs i
  change 0<rate v.a v.m at pp
  change rate v.b v.n<0 at nn
  constructor
  · by_contra! absent
    have stay (k:ℕ):(stage (i+k)).b=v.b ∧ (stage (i+k)).n=v.n:=by
      induction k with
      | zero=>exact ⟨rfl,rfl⟩
      | succ k ih=>
        have h:=absent (i+k) (by omega)
        change ((stage (i+k)).next.b=v.b ∧ (stage (i+k)).next.n=v.n)
        simpa [next,h] using ih
    let R:= -rate v.b v.n
    have rp:0<R:=neg_pos.mpr nn
    obtain ⟨k,large⟩:=exists_nat_gt (D/R+(v.n:ℝ))
    have hi:=stage_height (i+k)
    have hn:=(stay k).2
    change 11+(i+k)≤(stage (i+k)).m+(stage (i+k)).n at hi
    have le_:(k:ℝ)≤(stage (i+k)).m+(v.n:ℝ):=by exact_mod_cast (by omega : k≤(stage (i+k)).m+v.n)
    have g:D/R<(stage (i+k)).m:=by linarith only [le_,large]
    have ub:=(determinant_controls_rates (i+k)).2
    rw [(stay k).1,hn] at ub
    exact (not_lt_of_ge ub) ((div_lt_iff₀ rp).mp g)
  · by_contra! absent
    have stay (k:ℕ):(stage (i+k)).a=v.a ∧ (stage (i+k)).m=v.m:=by
      induction k with
      | zero=>exact ⟨rfl,rfl⟩
      | succ k ih=>
        have h:(stage (i+k)).contracting=true:=by
          cases e:(stage (i+k)).contracting <;> first | rfl | exact False.elim (absent (i+k) (by omega) e)
        change ((stage (i+k)).next.a=v.a ∧ (stage (i+k)).next.m=v.m)
        simpa [next,h] using ih
    let R:=rate v.a v.m
    obtain ⟨k,large⟩:=exists_nat_gt (D/R+(v.m:ℝ))
    have hi:=stage_height (i+k)
    have hm:=(stay k).2
    change 11+(i+k)≤(stage (i+k)).m+(stage (i+k)).n at hi
    have le_:(k:ℝ)≤(stage (i+k)).n+(v.m:ℝ):=by exact_mod_cast (by omega : k≤(stage (i+k)).n+v.m)
    have g:D/R<(stage (i+k)).n:=by linarith only [le_,large]
    have ub:=(determinant_controls_rates (i+k)).1
    rw [(stay k).1,hm] at ub
    exact (not_lt_of_ge ub) ((div_lt_iff₀ pp).mp g)

#print axioms determinant_controls_rates
#print axioms later_trace_choices
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


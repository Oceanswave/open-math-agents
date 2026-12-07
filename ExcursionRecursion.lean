import ExcursionMaximum
namespace MinkowskiSeparation.Bisection.Excursion
open Set OMA.S_oeis_a048820
noncomputable def lowerMap (x:ℝ):ℝ:=x/(1+x)
noncomputable def upperMap (x:ℝ):ℝ:=1/(2-x)

private theorem lower_unit {x:ℝ} (hx:x∈Icc (0:ℝ) 1):lowerMap x∈Icc (0:ℝ) 1:=by
  have pos:0 < 1+x:=by linarith [hx.1]
  exact ⟨div_nonneg hx.1 pos.le,(div_le_one pos).mpr (by linarith)⟩
private theorem upper_unit {x:ℝ} (hx:x∈Icc (0:ℝ) 1):upperMap x∈Icc (0:ℝ) 1:=by
  have pos:0 < 2-x:=by linarith [hx.2]
  exact ⟨div_nonneg zero_le_one pos.le,(div_le_one pos).mpr (by linarith [hx.2])⟩

private theorem cover {u:ℝ} (hu:u∈Icc (0:ℝ) 1):∃ v∈Icc (0:ℝ) 1, u=lowerMap v ∨ u=upperMap v:=by
  by_cases h:u ≤ 1/2
  · have p:0 < 1-u:=by linarith
    refine ⟨u/(1-u),⟨div_nonneg hu.1 p.le,(div_le_one p).mpr (by linarith)⟩,Or.inl ?_⟩
    unfold lowerMap
    have e:1+u/(1-u)=1/(1-u):=by field_simp;ring
    rw [e];field_simp
  · have p:0 < u:=by linarith
    refine ⟨2-1/u,⟨?_,?_⟩,Or.inr ?_⟩
    · have h':1/u ≤ 2:=(div_le_iff₀ p).mpr (by linarith)
      linarith
    · have h':1 ≤ 1/u:=(le_div_iff₀ p).mpr (by linarith [hu.2])
      linarith
    · simp [upperMap]

private theorem split_net {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M v:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M) (hv:v∈Icc (0:ℝ) 1):
    net f q e M (lowerMap v)=net f q (q+e) (2*M) v ∧
    net f q e M (upperMap v)=1/(q*(q+e))-1/(2*M)+net f (q+e) e (2*M) v:=by
  have p:0 < 1+v:=by linarith [hv.1]
  have d:0 < 2-v:=by linarith [hv.2]
  have sum:=add_pos qp ep
  have leftBlend:blend q e (lowerMap v)*(1+v)=blend q (q+e) v:=by
    unfold blend lowerMap;field_simp;ring
  have rightBlend:blend q e (upperMap v)*(2-v)=blend (q+e) e v:=by
    unfold blend upperMap;field_simp;ring
  have lspan:span q e (lowerMap v)=span q (q+e) v:=by
    have b1:=blend_pos qp ep (lower_unit hv)
    rw [span,span,←leftBlend]
    change (v/(1+v))/(q*blend q e (lowerMap v))=_
    field_simp
  have rspan:span q e (upperMap v)=1/(q*(q+e))+span (q+e) e v:=by
    have b1:=blend_pos qp ep (upper_unit hv)
    have b2:=blend_pos sum ep hv
    rw [span,span]
    change (1/(2-v))/(q*blend q e (upperMap v))=_
    field_simp
    unfold blend upperMap at *
    field_simp at * <;> ring_nf at *
  have flip:1-lowerMap (1-v)=upperMap v:=by
    unfold upperMap lowerMap;rw [show 1+(1-v)=2-v by ring];field_simp;ring
  have rev:1-v∈Icc (0:ℝ) 1:=⟨by linarith [hv.2],by linarith [hv.1]⟩
  have lo:f (lowerMap v)=f v/2:=hf.2.2.2.2 v hv
  have opp:=hf.2.2.2.1 (lowerMap (1-v)) (lower_unit rev)
  rw [flip] at opp
  have inner:f (lowerMap (1-v))=f (1-v)/2:=hf.2.2.2.2 (1-v) rev
  rw [inner,hf.2.2.2.1 v hv] at opp
  constructor
  · unfold net;rw [lspan,lo];ring
  · unfold net;rw [rspan,opp];ring

theorem critical_recursion {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):
    critical f q e M=max (critical f q (q+e) (2*M)) (1/(q*(q+e))-1/(2*M)+critical f (q+e) e (2*M)):=by
  have sum:=add_pos qp ep
  obtain ⟨a,ha,aval,_⟩:=critical_attained (M:=M) hf qp ep
  obtain ⟨l,hl,lval,_⟩:=critical_attained (M:=2*M) hf qp sum
  obtain ⟨r,hr,rval,_⟩:=critical_attained (M:=2*M) hf sum ep
  apply le_antisymm
  · obtain ⟨v,hv,eq|eq⟩:=cover ha
    · rw [←aval,eq,(split_net hf qp ep Mp hv).1]
      exact le_max_of_le_left (le_critical hf qp sum hv)
    · rw [←aval,eq,(split_net hf qp ep Mp hv).2]
      exact le_max_of_le_right (add_le_add le_rfl (le_critical hf sum ep hv))
  · apply max_le
    · rw [←lval,←(split_net hf qp ep Mp hl).1];exact le_critical hf qp ep (lower_unit hl)
    · rw [←rval,←(split_net hf qp ep Mp hr).2];exact le_critical hf qp ep (upper_unit hr)

#print axioms critical_recursion
end MinkowskiSeparation.Bisection.Excursion

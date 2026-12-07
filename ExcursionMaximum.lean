import ExcursionGridCriterion
namespace MinkowskiSeparation.Bisection.Excursion
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Bisection.FanDecision

noncomputable def critical (f:ℝ→ℝ) (q e M:ℝ):ℝ :=
  sSup (net f q e M '' Icc 0 1)

theorem critical_attained {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ}
    (qp:0 < q) (ep:0 < e):
    ∃ t∈Icc (0:ℝ) 1, net f q e M t=critical f q e M ∧
      ∀ u∈Icc (0:ℝ) 1, net f q e M u ≤ critical f q e M:=by
  obtain ⟨t,ht,hm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) (continuous_net (M:=M) hf qp ep)
  have greatest:IsGreatest (net f q e M '' Icc 0 1) (net f q e M t):=by
    refine ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩;exact hm hu
  have heq:critical f q e M=net f q e M t:=greatest.isLUB.csSup_eq ⟨_,greatest.1⟩
  refine ⟨t,ht,heq.symm,?_⟩
  intro u hu;rw [heq];exact hm hu

theorem critical_lt_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M E:ℝ}
    (qp:0 < q) (ep:0 < e):
    critical f q e M < E ↔ ∀ t∈Icc (0:ℝ) 1,net f q e M t < E:=by
  obtain ⟨a,ha,hval,hub⟩:=critical_attained (M:=M) hf qp ep
  exact ⟨fun h t ht=>(hub t ht).trans_lt h,fun h=>hval ▸ h a ha⟩

theorem le_critical {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M u:ℝ}
    (qp:0 < q) (ep:0 < e) (hu:u∈Icc (0:ℝ) 1):net f q e M u ≤ critical f q e M:=
  (critical_attained (M:=M) hf qp ep).choose_spec.2.2 u hu

theorem critical_bounds {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):
    max 0 (1/(q*e)-1/M) ≤ critical f q e M ∧ critical f q e M ≤ 1/(q*e):=by
  have z:=le_critical (M:=M) hf qp ep (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  have o:=le_critical (M:=M) hf qp ep (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  obtain ⟨a,ha,value,_⟩:=critical_attained (M:=M) hf qp ep
  have sp:=span_mono qp ep ha (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) ha.2
  have fa:=MinkowskiLocalSlopes.Mesh.locate hf ha 0
  obtain ⟨i,_,_,_,fl,_⟩:=fa
  have non:0 ≤ f a:=by push_cast at fl;simp at fl;exact (Nat.cast_nonneg i).trans fl
  constructor
  · apply max_le
    · simpa [net,span,blend,hf.2.1] using z
    · simpa [net,span,blend,hf.2.2.1] using o
  · rw [←value];unfold net
    exact (sub_le_self _ (div_nonneg non Mp.le)).trans (by simpa [span,blend] using sp)

theorem critical_sibling {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    (∃ d:ℕ,extinct d (other (registers n))=true) ↔
      critical f (medDen n) (outerDen (registers n)) (2^(17+n)) < |f (medPoint n)-medPoint n|:=by
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have e:0 < (outerDen (registers n):ℝ):=by exact_mod_cast epos n
  rw [eventual_grid hf,critical_lt_iff hf q e,strict_iff_grid hf q e (by positivity)]

#print axioms critical_sibling
end MinkowskiSeparation.Bisection.Excursion

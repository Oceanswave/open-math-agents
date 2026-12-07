import NarrowMediantBand
import RealFareyConjugacy
namespace MinkowskiSeparation.Bisection.Excursion
open MinkowskiSeparation.Bisection MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

noncomputable def blend (q e t:ℝ):ℝ:=q*(1-t)+e*t
noncomputable def span (q e t:ℝ):ℝ:=t/(q*blend q e t)
noncomputable def net (f:ℝ→ℝ) (q e M t:ℝ):ℝ:=span q e t-f t/M
noncomputable def sample (q e M:ℝ) (h i:ℕ):ℝ:=span q e (point h i)-(i:ℝ)/((2:ℝ)^h*M)

theorem blend_pos {q e t:ℝ} (qp:0 < q) (ep:0 < e) (ht:t∈Icc (0:ℝ) 1):0 < blend q e t:=by
  unfold blend
  by_cases z:t=0
  · subst t;simpa using qp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg qp.le (sub_nonneg.mpr ht.2)) (mul_pos ep (lt_of_le_of_ne ht.1 (Ne.symm z)))

theorem span_mono {q e:ℝ} (qp:0 < q) (ep:0 < e):MonotoneOn (span q e) (Icc (0:ℝ) 1):=by
  intro x hx y hy xy
  unfold span
  apply (div_le_div_iff₀ (mul_pos qp (blend_pos qp ep hx)) (mul_pos qp (blend_pos qp ep hy))).mpr
  have non:=mul_nonneg (sq_nonneg q) (sub_nonneg.mpr xy)
  unfold blend;nlinarith only [non]

theorem continuous_net {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ} (qp:0 < q) (ep:0 < e):
    ContinuousOn (net f q e M) (Icc (0:ℝ) 1):=by
  apply ContinuousOn.sub _ (hf.1.div_const M)
  unfold span
  apply ContinuousOn.div continuousOn_id
  · unfold blend;fun_prop
  · intro u hu;exact (mul_pos qp (blend_pos qp ep hu)).ne'

theorem sample_exact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ} {h i:ℕ} (hi:i ≤ 2^h):
    sample q e M h i=net f q e M (point h i):=by
  unfold sample net;rw [(mesh_value hf hi).2,div_div]

theorem sample_ceiling {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M) (h:ℕ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ∃ i:ℕ,0 < i ∧ i ≤ 2^h ∧ net f q e M t ≤ sample q e M h i+1/((2:ℝ)^h*M):=by
  obtain ⟨i,ib,_,up,low,_⟩:=locate hf ht h
  have sz:i+1 ≤ 2^h:=by omega
  have monot:=span_mono qp ep ht (mesh_value hf sz).1 up
  refine ⟨i+1,by omega,sz,?_⟩
  have P:0 < (2:ℝ)^h:=by positivity
  have dy:(i:ℝ)/((2:ℝ)^h*M) ≤ f t/M:=by
    rw [←div_div];apply div_le_div_of_nonneg_right _ Mp.le
    exact (div_le_iff₀ P).mpr (by linarith only [low,mul_comm (f t) ((2:ℝ)^h)])
  dsimp only [net,sample];push_cast; linarith only [monot,dy,add_div (i:ℝ) 1 ((2:ℝ)^h*M)]

theorem strict_iff_grid {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M E:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):
    (∀ t∈Icc (0:ℝ) 1,net f q e M t < E) ↔
      ∃ h:ℕ,∀ i:ℕ,0 < i → i ≤ 2^h → sample q e M h i+1/((2:ℝ)^h*M) < E:=by
  constructor
  · intro all
    obtain ⟨u,hu,maximal⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) (continuous_net (M:=M) hf qp ep)
    have gap:0 < E-net f q e M u:=sub_pos.mpr (all u hu)
    obtain ⟨h,scale⟩:=pow_unbounded_of_one_lt (1/(M*(E-net f q e M u))) (by norm_num : (1:ℝ)<2)
    have step:1/((2:ℝ)^h*M) < E-net f q e M u:=by
      apply (div_lt_iff₀ (mul_pos (by positivity) Mp)).mpr
      nlinarith only [(div_lt_iff₀ (mul_pos Mp gap)).mp scale]
    refine ⟨h,?_⟩
    intro i _ size
    have val:net f q e M (point h i) ≤ net f q e M u:=maximal (mesh_value hf size).1
    rw [sample_exact hf size];linarith only [val,step]
  · rintro ⟨h,all⟩ u hu
    obtain ⟨i,ip,sz,upper⟩:=sample_ceiling hf qp ep Mp h hu
    exact upper.trans_lt (all i ip sz)

theorem no_equality_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M E:ℝ}
    (qp:0 < q) (ep:0 < e) (pos:0 < E):
    (∀ u∈Icc (0:ℝ) 1,net f q e M u≠E) ↔ ∀ u∈Icc (0:ℝ) 1,net f q e M u < E:=by
  constructor
  · intro none u hu
    by_contra! bad
    have z:net f q e M 0=0:=by simp [net,span,hf.2.1]
    have sub:Icc (0:ℝ) u ⊆ Icc (0:ℝ) 1:=fun _ h=>⟨h.1,h.2.trans hu.2⟩
    obtain ⟨v,hv,eq⟩:=intermediate_value_Icc hu.1 ((continuous_net (M:=M) hf qp ep).mono sub)
      (show E∈Icc (net f q e M 0) (net f q e M u) from ⟨z.le.trans pos.le,bad⟩)
    exact none v (sub hv) eq
  · intro h t ht;exact (h t ht).ne

#print axioms strict_iff_grid
#print axioms no_equality_iff
end MinkowskiSeparation.Bisection.Excursion



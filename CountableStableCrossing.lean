import StableCrossingSplit
namespace MinkowskiSeparation.Crossing
open Set

private structure DownBox (g:ℝ→ℝ) (a b:ℝ) where
  l:ℝ
  r:ℝ
  lo:a ≤ l
  hi:r ≤ b
  lt:l<r
  pos:0<g l
  neg:g r<0

private theorem avoid_one {g:ℝ→ℝ} (cont:Continuous g) {a b:ℝ}
    (none:¬∃x,Stable g a b x) (w:DownBox g a b) (z:ℝ):
    ∃v:DownBox g a b,Icc v.l v.r⊆Icc w.l w.r ∧ z∉Icc v.l v.r:=by
  rcases stable_or_split cont w.lt w.pos w.neg with ⟨x,s,F,l,r,L,R,P,N⟩|⟨u,v,lu,uv,vr,nu,pv⟩
  · exact (none ⟨x,⟨w.lo.trans_lt s.1,s.2.trans_le w.hi⟩,F,l,r,L,R,P,N⟩).elim
  · by_cases left:z ≤ u
    · refine ⟨⟨v,w.r,w.lo.trans (lu.trans uv).le,w.hi,vr,pv,w.neg⟩,?_,?_⟩
      · exact Icc_subset_Icc (lu.trans uv).le le_rfl
      · intro X;exact (not_le_of_gt (left.trans_lt uv)) X.1
    · refine ⟨⟨w.l,u,w.lo,(uv.trans vr).le.trans w.hi,lu,w.pos,nu⟩,?_,?_⟩
      · exact Icc_subset_Icc le_rfl (uv.trans vr).le
      · exact fun X=>left X.2

theorem countable_zeros_stable {g:ℝ→ℝ} (cont:Continuous g) {a b:ℝ}
    (ab:a<b) (pa:0<g a) (nb:g b<0) (count:(Icc a b ∩ g ⁻¹' {0}).Countable):
    ∃x,Stable g a b x:=by
  classical
  by_contra no
  obtain ⟨e,all_⟩:=countable_iff_exists_subset_range.mp count
  let choose_ (w:DownBox g a b) (n:ℕ):DownBox g a b:=Classical.choose (avoid_one cont no w (e n))
  have pick (w:DownBox g a b) (n:ℕ):Icc (choose_ w n).l (choose_ w n).r⊆Icc w.l w.r ∧
      e n∉Icc (choose_ w n).l (choose_ w n).r:=Classical.choose_spec (avoid_one cont no w (e n))
  let seq:ℕ→DownBox g a b:=Nat.rec ⟨a,b,le_rfl,le_rfl,ab,pa,nb⟩ (fun n w=>choose_ w n)
  let K:=fun n=>Icc (seq n).l (seq n).r ∩ g ⁻¹' {0}
  have nested (n:ℕ):K (n+1)⊆K n:=fun _ h=>⟨(pick (seq n) n).1 h.1,h.2⟩
  have non (n:ℕ):(K n).Nonempty:=by
    let W:=seq n
    obtain ⟨y,win,F⟩:=intermediate_value_Icc' W.lt.le cont.continuousOn ⟨W.neg.le,W.pos.le⟩
    exact ⟨y,win,F⟩
  have closed (n:ℕ):IsClosed (K n):=isClosed_Icc.inter (isClosed_singleton.preimage cont)
  have compact:IsCompact (K 0):=isCompact_Icc.inter_right (isClosed_singleton.preimage cont)
  obtain ⟨x,X⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K nested non compact closed
  have X0:x∈Icc a b ∩ g ⁻¹' {0}:=mem_iInter.mp X 0
  obtain ⟨j,eq⟩:=all_ X0
  have B:=(mem_iInter.mp X (j+1)).1
  exact (pick (seq j) j).2 (eq ▸ B)
#print axioms countable_zeros_stable
end MinkowskiSeparation.Crossing

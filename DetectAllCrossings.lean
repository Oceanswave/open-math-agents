import CensusBrackets
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology

theorem nearby_crossing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l r p q:ℝ}
    (lo:5/12≤l) (hi:r≤3/7) (pi:p∈Ioo l r) (qi:q∈Ioo l r) (pos:p<f p) (neg:f q<q):
    ∀ᶠ k:ℕ in atTop,∃ j∈crossingEdges k, l < point (5+k) j ∧ point (5+k) j < r := by
  have dom {t:ℝ} (t_:t∈Ioo l r): t∈Icc (0:ℝ) 1:=⟨by linarith [t_.1],by linarith [t_.2]⟩
  have cont {t:ℝ} (t_:t∈Ioo l r):ContinuousAt f t:=hf.1.continuousAt (Icc_mem_nhds (by linarith [t_.1]) (by linarith [t_.2]))
  have A:{t:ℝ|t∈Ioo l r ∧ t<f t}∈𝓝 p:=Filter.inter_mem (Ioo_mem_nhds pi.1 pi.2) (continuousAt_id.eventually_lt (cont pi) pos)
  have B:{t:ℝ|t∈Ioo l r ∧ f t<t}∈𝓝 q:=Filter.inter_mem (Ioo_mem_nhds qi.1 qi.2) ((cont qi).eventually_lt continuousAt_id neg)
  obtain ⟨N,na⟩:=row_at hf (dom pi) A
  obtain ⟨M,mb⟩:=row_at hf (dom qi) B
  refine eventually_atTop.mpr ⟨max N M,?_⟩
  intro k late
  obtain ⟨u,uf,wu,pu⟩:=na (5+k) (by omega)
  obtain ⟨v,vf,wv,qv⟩:=mb (5+k) (by omega)
  let n:=5+k
  change point n u∈Ioo l r at wu
  change point n v∈Ioo l r at wv
  have pu':higher n u:=(sign_mesh hf uf.le).mpr pu
  have qv':¬higher n v:=(fun t=>not_lt_of_ge qv.le ((sign_mesh hf vf.le).mp t))
  have detect {a b:ℕ} (ab:a<b) (fit:b<2^n) (av:point n a∈Ioo l r) (bv:point n b∈Ioo l r)
      (diff:¬(higher n a ↔ higher n b)):
      ∃ j∈crossingEdges k,l < point n j ∧ point n j < r := by
    have step:∃ j:ℕ,a≤j ∧ j<b ∧ ¬(higher n j ↔ higher n (j+1)):=by
      by_cases atA:higher n a
      · obtain ⟨j,aj,jb,s,t⟩:=adjacent_change ab atA (fun z=>diff (iff_of_true atA z))
        exact ⟨j,aj,jb,fun e=>t (e.mp s)⟩
      · have atB:higher n b:=by by_contra! t;exact diff (iff_of_false atA t)
        obtain ⟨j,aj,jb,s,t⟩:=adjacent_change (P:=fun j=>¬higher n j) ab atA (not_not_intro atB)
        exact ⟨j,aj,jb,fun e=>t (fun w=>s (e.mpr w))⟩
    obtain ⟨j,aj,jb,op⟩:=step
    have left:=av.1.trans_le (point_order aj (by omega : j≤2^n))
    have right:point n j<r:=(point_order jb.le fit.le).trans_lt bv.2
    obtain ⟨e,g⟩:=seed_point_values k
    have sj:=seed_fits k
    have L:13*2^k≤j:=by
      by_contra! bad
      exact not_lt_of_ge (e ▸ point_order bad.le (by omega : 13*2^k≤2^(5+k))) (lo.trans_lt left)
    have R:j<14*2^k:=by
      by_contra! bad
      exact not_lt_of_ge (g ▸ point_order bad (by omega : j≤2^n)) (right.trans_le hi)
    exact ⟨j,(crossing_iff ..).mpr ⟨⟨L,R⟩,op⟩,left,right⟩
  rcases lt_trichotomy u v with order|eq|order
  · exact detect order vf wu wv (fun t=>qv' (t.mp pu'))
  · exact (qv' (eq ▸ pu')).elim
  · exact detect order uf wv wu (fun t=>qv' (t.mpr pu'))

theorem finite_spacing (S:Finset ℝ):∃ e:ℝ,0<e ∧ ∀ x∈S,∀ y∈S,x≠y → 3*e≤|x-y|:=by
  classical
  let D:=((insert 1 ((S×ˢS).image (fun p:ℝ×ℝ=>|p.1-p.2|))).filter (fun t=>0<t))
  have ne:D.Nonempty:=⟨1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,by norm_num⟩⟩
  have least:=D.min'_mem ne
  have p:= (Finset.mem_filter.mp least).2
  refine ⟨D.min' ne/3,by positivity,?_⟩
  intro x hx y hy diff
  have m:|x-y|∈D:=Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩),abs_pos.mpr (sub_ne_zero.mpr diff)⟩
  linarith only [D.min'_le _ m]

theorem detect_finite_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℝ)
    (inside:∀ x∈S,x∈Ioo (5/12:ℝ) (3/7) ∧ f x=x)
    (noc:∀ x∈S,¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)):
    ∀ᶠ k:ℕ in atTop,S.card≤(crossingEdges k).card:=by
  classical
  obtain ⟨e,ep,space⟩:=finite_spacing S
  have finds (x:ℝ) (hx:x∈S):∀ᶠ k:ℕ in atTop,∃ j∈crossingEdges k,|point (5+k) j-x|<e:=by
    let l:=max (5/12:ℝ) (x-e)
    let r:=min (3/7:ℝ) (x+e)
    obtain ⟨wx,fx⟩:=inside x hx
    have lx:l<x:=max_lt wx.1 (by linarith)
    have xr:x<r:=lt_min wx.2 (by linarith)
    have nh:=Ioo_mem_nhds lx xr
    have pos:∃ p∈Ioo l r,p<f p:=by
      by_contra! no
      apply noc x hx
      left
      filter_upwards [nh] with y hy
      change f y-y≤f x-x
      rw [fx];linarith only [no y hy]
    have neg:∃ q∈Ioo l r,f q<q:=by
      by_contra! no
      apply noc x hx
      right
      filter_upwards [nh] with y hy
      change f x-x≤f y-y
      rw [fx];linarith only [no y hy]
    obtain ⟨p,wp,fp⟩:=pos
    obtain ⟨q,wq,fq⟩:=neg
    filter_upwards [nearby_crossing hf (le_max_left .. : 5/12≤l) (min_le_left .. : r≤3/7) wp wq fp fq] with k h
    obtain ⟨j,w,a,b⟩:=h
    refine ⟨j,w,abs_lt.mpr ⟨?_,?_⟩⟩
    · linarith only [le_max_right (5/12:ℝ) (x-e),a]
    · linarith only [min_le_right (3/7:ℝ) (x+e),b]
  filter_upwards [(Filter.eventually_all_finset S).mpr finds] with k all_
  have each (x:S):∃ j∈crossingEdges k,|point (5+k) j-x.val|<e:=all_ x.val x.property
  choose j mem near using each
  have inj:Function.Injective j:=by
    intro x y eq
    by_contra! n
    have ne:x.val≠y.val:=fun v=>n (Subtype.ext v)
    have a:=abs_lt.mp (near x)
    have b:=abs_lt.mp (near y)
    rw [eq] at a
    have d:=space x.val x.property y.val y.property ne
    rcases le_total x.val y.val with xy|yx
    · rw [abs_of_nonpos (sub_nonpos.mpr xy)] at d;linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr yx)] at d;linarith
  have sub:S.attach.image j⊆crossingEdges k:=by
    rintro _ h;obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp h;exact mem x
  have size:=Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ inj,Finset.card_attach] at size

#print axioms detect_finite_fixed
end MinkowskiSeparation.MixedGrowth.Chords


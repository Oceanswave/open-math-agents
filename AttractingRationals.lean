import OneSidedRationals
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

private theorem avoid_small {x : ℝ} (irr : Irrational x) (B : ℕ) :
    ∃ δ>0,∀ p q : ℕ,p≤q → |(p:ℝ)/q-x|<δ → B<q := by
  let small : Finset ℝ:=((Finset.range (B+1)) ×ˢ (Finset.range (B+1))).image
    (fun z:ℕ×ℕ=>(z.1:ℝ)/z.2)
  have outside : x∈(small:Set ℝ)ᶜ:=by
    intro h
    obtain ⟨⟨p,q⟩,_,e⟩:=Finset.mem_image.mp h
    apply irr
    exact ⟨(p:ℚ)/q,by push_cast;exact e⟩
  have open_:=small.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ,pos,ball⟩:=Metric.isOpen_iff.mp open_ x outside
  refine ⟨δ,pos,?_⟩
  intro p q pq near
  by_contra! low
  have mem : (p:ℝ)/q∈small:=Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,rfl⟩
  exact ball (show (p:ℝ)/q∈Metric.ball x δ by simpa [Metric.mem_ball,Real.dist_eq] using near) mem

theorem recurrent_rational {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) (1/2)) (hb : b∈Ioo (0:ℝ) (1/2)) (ab : a<b)
    (fa : f a=a) (fb : f b=b) (B : ℕ) :
    ∃ p q : ℕ,B<q ∧ (p:ℝ)/q∈Ioo a b ∧ |f ((p:ℝ)/q)-(p:ℝ)/q|<1/(q:ℝ)^2 := by
  let h:=fun t=>f t-t
  have domain : Icc a b⊆Icc (0:ℝ) 1:=fun t m=>⟨ha.1.le.trans m.1,by linarith [m.2,hb.2]⟩
  have cont : ContinuousOn h (Icc a b):=(hf.1.mono domain).sub continuousOn_id
  have mono:=Orbit.increasing hf
  by_cases peak : ∃ r∈Icc a b,0<h r
  · obtain ⟨r,hr,pos⟩:=peak
    let zeros:=Icc r b ∩ h ⁻¹' ({0}:Set ℝ)
    have sub : Icc r b⊆Icc a b:=fun _ m=>⟨hr.1.trans m.1,m.2⟩
    have closed : IsClosed zeros := (cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have compact:=isCompact_Icc.of_isClosed_subset closed inter_subset_left
    obtain ⟨z,hz,minimal⟩:=compact.exists_isLeast ⟨b,⟨⟨hr.2,le_rfl⟩,by simp [h,fb]⟩⟩
    have fz : f z=z:=sub_eq_zero.mp (show h z=0 from hz.2)
    have rz : r<z:=lt_of_le_of_ne hz.1.1 (by rintro rfl;exact (ne_of_gt pos) (by simp [h,fz]))
    have inside_ : z∈Ioo (0:ℝ) (1/2):=⟨ha.1.trans_le (sub hz.1).1,hz.1.2.trans_lt hb.2⟩
    have irr:=Orbit.left_irrational hf inside_ fz
    obtain ⟨δ,dpos,avoid⟩:=avoid_small irr B
    obtain ⟨p,q,qp,after,up,close⟩:=approximate_left hf ⟨inside_.1,by linarith [inside_.2]⟩ irr (lt_min dpos (sub_pos.mpr rz))
    let t:=(p:ℝ)/q
    have rt : r<t:=by dsimp [t];linarith only [after,min_le_right δ (z-r)]
    have loc : t∈Ioo a b:=⟨hr.1.trans_lt rt,up.trans_le hz.1.2⟩
    have nonneg : 0≤h t:=by
      by_contra! neg
      have rt' : Icc r t⊆Icc a b:=fun u hu=>⟨hr.1.trans hu.1,hu.2.trans loc.2.le⟩
      obtain ⟨u,hu,zero⟩:=intermediate_value_Icc' rt.le (cont.mono rt') (show (0:ℝ)∈Icc (h t) (h r) from ⟨neg.le,pos.le⟩)
      have le:=minimal (show u∈zeros from ⟨⟨hu.1,hu.2.trans loc.2.le⟩,zero⟩)
      exact (not_le.mpr up) (le.trans hu.2)
    have fbound:=mono (domain ⟨loc.1.le,loc.2.le⟩) (domain (sub hz.1)) up.le
    rw [fz] at fbound
    have pq : p≤q:=by exact_mod_cast (div_le_one (by exact_mod_cast qp : 0<(q:ℝ))).mp (by linarith [loc.2,hb.2] : t≤1)
    have far:=avoid p q pq (by rw [abs_of_nonpos (sub_nonpos.mpr up.le)];linarith only [after,min_le_left δ (z-r)])
    exact ⟨p,q,far,loc,by rw [abs_of_nonneg nonneg];exact (sub_le_sub_right fbound t).trans_lt close⟩
  · have irr:=Orbit.left_irrational hf ha fa
    obtain ⟨δ,dpos,avoid⟩:=avoid_small irr B
    obtain ⟨p,q,qp,lo,early,close⟩:=approximate_right hf ⟨ha.1,by linarith [ha.2]⟩ irr (lt_min dpos (sub_pos.mpr ab))
    let t:=(p:ℝ)/q
    have tb : t<b:=by dsimp [t];linarith only [early,min_le_right δ (b-a)]
    have loc : t∈Icc a b:=⟨lo.le,tb.le⟩
    have nonpos : h t≤0:=le_of_not_gt (fun pos=>peak ⟨t,loc,pos⟩)
    have lower:=mono (domain ⟨le_rfl,ab.le⟩) (domain loc) lo.le
    rw [fa] at lower
    have pq : p≤q:=by exact_mod_cast (div_le_one (by exact_mod_cast qp : 0<(q:ℝ))).mp (by linarith [hb.2] : t≤1)
    have far:=avoid p q pq (by rw [abs_of_nonneg (sub_nonneg.mpr lo.le)];linarith only [early,min_le_left δ (b-a)])
    exact ⟨p,q,far,⟨lo,tb⟩,by rw [abs_of_nonpos nonpos];change -(f t-t)<_;linarith only [lower,close]⟩
#print axioms recurrent_rational
end MinkowskiSeparation


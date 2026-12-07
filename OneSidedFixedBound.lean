import SeparationMesh
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

def Inward (f:ℝ→ℝ) (z:ℝ) := ∃ δ:ℝ,0<δ ∧
    ((∀ t:ℝ,z-δ<t → t<z → t≤f t) ∨ (∀ t:ℝ,z<t → t<z+δ → f t≤t))

theorem inward_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b) :
    ∃ z∈Icc a b,f z=z ∧ Inward f z := by
  let h:=fun t=>f t-t
  have domain : Icc a b⊆Icc (0:ℝ) 1:=fun t m=>⟨ha.1.le.trans m.1,by linarith [m.2,hb.2]⟩
  have cont : ContinuousOn h (Icc a b):=(hf.1.mono domain).sub continuousOn_id
  by_cases peak : ∃ r∈Icc a b,0<h r
  · obtain ⟨r,hr,pos⟩:=peak
    let zeros:=Icc r b ∩ h ⁻¹' ({0}:Set ℝ)
    have sub : Icc r b⊆Icc a b:=fun _ m=>⟨hr.1.trans m.1,m.2⟩
    have closed : IsClosed zeros:=(cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have compact:=isCompact_Icc.of_isClosed_subset closed inter_subset_left
    obtain ⟨z,hz,minimal⟩:=compact.exists_isLeast ⟨b,⟨⟨hr.2,le_rfl⟩,by simp [h,fb]⟩⟩
    have fz : f z=z:=sub_eq_zero.mp (show h z=0 from hz.2)
    have rz : r<z:=lt_of_le_of_ne hz.1.1 (by rintro rfl;exact (ne_of_gt pos) (by simp [h,fz]))
    refine ⟨z,sub hz.1,fz,z-r,sub_pos.mpr rz,Or.inl ?_⟩
    intro t lo up
    have rt : r<t:=by linarith
    by_contra! neg
    have rt' : Icc r t⊆Icc a b:=fun u hu=>⟨hr.1.trans hu.1,hu.2.trans (up.le.trans hz.1.2)⟩
    obtain ⟨u,hu,zero⟩:=intermediate_value_Icc' rt.le (cont.mono rt') (show (0:ℝ)∈Icc (h t) (h r) from ⟨sub_nonpos.mpr neg.le,pos.le⟩)
    exact (not_le.mpr up) ((minimal (show u∈zeros from ⟨⟨hu.1,hu.2.trans (up.le.trans hz.1.2)⟩,zero⟩)).trans hu.2)
  · refine ⟨a,⟨le_rfl,ab.le⟩,fa,b-a,sub_pos.mpr ab,Or.inr ?_⟩
    intro t lo up
    exact sub_nonpos.mp (le_of_not_gt fun pos=>peak ⟨t,⟨lo.le,by linarith⟩,pos⟩)

def Centered (n i:ℕ) (z:ℝ) := 4*(i:ℝ)+1≤4*(2:ℝ)^n*z ∧ 4*(2:ℝ)^n*z≤4*i+3

theorem inward_centered_bound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ}
    (mem:z∈Icc (0:ℝ) 1) (fz:f z=z) (slow:Inward f z) :
    ∃ N:ℕ,∀ n i:ℕ,N≤n → i<2^n → Centered n i z → (vertex n i).2*(vertex n (i+1)).2≤4*2^n := by
  obtain ⟨δ,dp,side⟩:=slow
  obtain ⟨N,hiN⟩:=exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro n i large hi center
  have dn : 0<(n:ℝ)+1:=by positivity
  have width_ : point n (i+1)-point n i<δ:=by
    apply (MinkowskiLocalSlopes.Mesh.Orbit.narrow n i hi).trans_lt
    apply (div_lt_iff₀ dn).mpr
    have nbig : (N:ℝ)≤n:=by exact_mod_cast large
    have t:=(div_lt_iff₀ dp).mp hiN
    nlinarith only [mul_le_mul_of_nonneg_right nbig dp.le,t,dp]
  obtain ⟨lo,up⟩:=center
  obtain ⟨lm,lv⟩:=mesh_value hf hi.le
  obtain ⟨rm,rv⟩:=mesh_value hf (show i+1≤2^n by omega)
  push_cast at rv
  have mp:0<(2:ℝ)^n:=by positivity
  have yl : (i:ℝ)/2^n<z:=(div_lt_iff₀ mp).mpr (by nlinarith only [lo])
  have yr : z<((i:ℝ)+1)/2^n:=(lt_div_iff₀ mp).mpr (by nlinarith only [up])
  have xl : point n i<z:=by
    by_contra! h
    have le:=Orbit.increasing hf mem lm h
    rw [fz,lv] at le;linarith
  have xr : z<point n (i+1):=by
    by_contra! h
    have le:=Orbit.increasing hf rm mem h
    rw [fz,rv] at le;linarith
  have error : 1/(4*(2:ℝ)^n)≤point n (i+1)-point n i:=by
    rcases side with left|right
    · have hh:=left _ (by linarith only [xr,width_]) xl
      rw [lv] at hh
      have gap : 1/(4*(2:ℝ)^n)≤z-(i:ℝ)/2^n:=by field_simp;nlinarith only [lo]
      linarith only [gap,hh,xr]
    · have hh:=right _ xr (by linarith only [xl,width_])
      rw [rv] at hh
      have gap : 1/(4*(2:ℝ)^n)≤((i:ℝ)+1)/2^n-z:=by field_simp;nlinarith only [up]
      linarith only [gap,hh,xl]
  rw [width n i hi] at error
  have bp : 0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have cp : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have bound:=(div_le_div_iff₀ (by positivity : 0<4*(2:ℝ)^n) (mul_pos bp cp)).mp error
  simpa only [one_mul] using (show (vertex n i).2*(vertex n (i+1)).2≤4*2^n by exact_mod_cast (by simpa only [one_mul] using bound : ((vertex n i).2:ℝ)*(vertex n (i+1)).2≤4*(2:ℝ)^n))
#print axioms inward_centered_bound
end MinkowskiSeparation


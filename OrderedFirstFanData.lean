import BirthParentVectors
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

theorem data_at_fan {c:ℝ} (all_:floorBound c) {b h u:ℕ} {s:Bool}
    (w:inner b h) (hit:edgeAt b h s (u+1)) (old:∀l≤u,¬edgeAt b h s l):
    FirstFanData c (θ b h s) (z b h s) (mass b h) (u+1):=by
  obtain ⟨center,high⟩:=(edgeAt_iff w s (u+1)).mp hit
  have fc:=all_ (b+1) (anchor h) w.1.le w.2.le
  have absC:|signedDisp b h s|=|disp (level b) (anchor h)|:=by cases s <;> simp [signedDisp]
  change c≤(qden b h:ℝ)^2*|disp (level b) (anchor h)| at fc
  rw [←absC,abs_of_pos center] at fc
  refine ⟨(theta_bounds b h s).1,(theta_bounds b h s).2,mass_pos b h,fc,?_,?_,fan_error_floor all_ w s,?_⟩
  · have hneg:neighborDisp b h s (u+1)<0:=by rw [neighbor_sign w];linarith only [high]
    have a:=fan_error_floor all_ w s (u+1)
    rw [fan_error_eq w,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)] at a
    rw [fan_error_eq w];linarith only [a]
  · intro l before
    have hp:0≤neighborDisp b h s l:=by
      by_contra! neg
      apply old l (by omega)
      rw [neighbor_sign w] at neg
      exact (edgeAt_iff w s l).mpr ⟨center,by linarith only [neg]⟩
    have a:=fan_error_floor all_ w s l
    rw [fan_error_eq w,abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)] at a
    rwa [fan_error_eq w]
  · obtain ⟨a,b⟩:=complementary b h s
    rw [←a,←b];exact fan_error_floor all_ w (!s)

theorem edge_late {n i:ℕ} (hit:reversedEdge n i):11432464<n:=
  (reversal_span MinkowskiConstruction.exists_question (Nat.lt_succ_self i) hit.1
    hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2).2

theorem ordered_trace_data {c:ℝ} (floor_:floorBound c) (rev:reversedRow)
    (cp:1/9 ≤ c):∃θ z M:ℝ,∃t:ℕ,0<t ∧ FirstFanData c θ z M t ∧
      ancestorTrace c z M 16 ⟨1-θ,-1,-1⟩ ⟨θ,1,1⟩:=by
  obtain ⟨b,h,t,s,w,tp,hit,ordered⟩:=first_ordered_fan rev
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero tp.ne'
  have old:∀l≤u,¬edgeAt b h s l:=by
    intro l earlier e
    have no:=(ordered_iff (b+1+l)).mp (ordered _ (by omega))
    unfold edgeAt level at e
    exact no _ (by simpa only [Nat.add_assoc] using e)
  have data:=data_at_fan floor_ w hit old
  have tmax:=first_age_bound (by linarith only [cp] : 0<c) data
  have tlt:(u+1:ℕ)<9:=by
    have v:=mul_le_mul_of_nonneg_right cp (Nat.cast_nonneg (u+1))
    exact_mod_cast (show ((u+1:ℕ):ℝ)<9 by linarith only [v,tmax])
  have late:11432464<level b+(u+1):=edge_late hit
  unfold level at late
  have enough:16 ≤ b:=by omega
  have cs:0<signedDisp b h s:=((edgeAt_iff w s (u+1)).mp hit).1
  obtain ⟨wl,wh⟩:=w
  rw [pow_succ] at wl wh
  have gr:=actual_trace floor_ s ⟨by rwa [pow_succ],by rwa [pow_succ]⟩
    (ordered _ (by omega : b+1<b+1+(u+1))) cs (i:=h) enough (by omega) (by omega) (by omega)
  have pars:=parent_vectors (b:=b) (h:=h) ⟨by rwa [pow_succ],by rwa [pow_succ]⟩ s
  refine ⟨θ b h s,z b h s,mass b h,u+1,tp,data,?_⟩
  cases s
  · obtain ⟨l,r⟩:=pars
    change vectorAt b h (5+b) (h+1) false=_ at l
    change vectorAt b h (5+b) h false=_ at r
    rw [←l,←r];exact trace_swap 16 gr
  · obtain ⟨l,r⟩:=pars
    change vectorAt b h (5+b) h true=_ at l
    change vectorAt b h (5+b) (h+1) true=_ at r
    rw [←l,←r];exact gr

#print axioms ordered_trace_data
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

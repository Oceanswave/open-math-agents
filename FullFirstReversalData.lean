import FullFareyHistory
import OrderedFirstFanData
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

theorem full_trace_data {c:ℝ} (floor_:floorBound c) (rev:reversedRow)
    (cp:1/9 ≤ c):∃θ z M:ℝ,∃t:ℕ,0<t ∧ FirstFanData c θ z M t ∧
      fullHistory c z M 16 1 ⟨1-θ,-1,-1⟩ ⟨θ,1,1⟩:=by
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
  have gr:=full_actual floor_ s ⟨by rwa [pow_succ],by rwa [pow_succ]⟩
    (ordered _ (by omega : b+1<b+1+(u+1))) cs 16 b h 1 enough (by omega) (by omega) (by omega)
  have pars:=parent_vectors (b:=b) (h:=h) ⟨by rwa [pow_succ],by rwa [pow_succ]⟩ s
  refine ⟨θ b h s,z b h s,mass b h,u+1,tp,data,?_⟩
  cases s
  · obtain ⟨l,r⟩:=pars
    change vectorAt b h (5+b) (h+1) false=_ at l
    change vectorAt b h (5+b) h false=_ at r
    rw [←l,←r];exact full_history_swap 16 1 _ _ gr
  · obtain ⟨l,r⟩:=pars
    change vectorAt b h (5+b) h true=_ at l
    change vectorAt b h (5+b) (h+1) true=_ at r
    rw [←l,←r];exact gr

#print axioms full_trace_data
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

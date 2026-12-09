import FirstReversalResidues
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
private abbrev lowerAngle:ℚ:=13971/16384
private abbrev upperAngle:ℚ:=6993/8192
private abbrev rows:=fanTable NarrowReversalAngles.C 4 false false lowerAngle upperAngle

structure ParameterBox (theta val M:ℝ):Prop where
  angleLow:(13971:ℝ)/16384≤theta
  angleHigh:theta≤6993/8192
  dispLow:49/400≤val
  dispHigh:val<1/8
  massLow:121/100<M
  massHigh:M<63/50
  ratioLow:39*M<400*val
  ratioHigh:400*val<41*M

private theorem impossible {z M:ℝ} (H:∀v∈rows,v.holds z M) (cut:Inequality) (i j k:ℕ)
    (yes:incompatible (((cut::rows)[i]?).getD ⟨0,0,0⟩) (((cut::rows)[j]?).getD ⟨0,0,0⟩) (((cut::rows)[k]?).getD ⟨0,0,0⟩)=true):
    ¬cut.holds z M:=by
  intro bad
  have good:∀v∈cut::rows,v.holds z M:=List.forall_mem_cons.mpr ⟨bad,H⟩
  exact incompatible_sound yes (holds_index good i) (holds_index good j) (holds_index good k)

private theorem enclose {theta val M:ℝ} (l:(13971:ℝ)/16384≤theta) (u:theta≤6993/8192)
    (base:49/400≤val) (H:∀v∈rows,v.holds val M):ParameterBox theta val M:=by
  have A:=impossible H ⟨1,0,1/8⟩ 5 0 6 (by decide +kernel)
  have B:=impossible H ⟨0,-1,-(121/100)⟩ 3 0 6 (by decide +kernel)
  have C:=impossible H ⟨0,1,63/50⟩ 1 0 3 (by decide +kernel)
  have D:=impossible H ⟨-1,39/400,0⟩ 1 0 3 (by decide +kernel)
  have E:=impossible H ⟨1,-(41/400),0⟩ 5 0 6 (by decide +kernel)
  norm_num [Inequality.holds] at A B C D E
  exact ⟨l,u,base,A,by linarith only [B],C,by linarith only [D],by linarith only [E]⟩

theorem boxed_first_reversal (fl:floorBound (49/400)) (rev:reversedRow):
    ∃b h:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s 4 ∧ (∀r<b+5,orderedRow r) ∧
      FirstFanData (49/400) (θ b h s) (z b h s) (mass b h) 4 ∧ ParameterBox (θ b h s) (z b h s) (mass b h):=by
  let c:=NarrowReversalAngles.C
  have fl':floorBound (c:ℝ):=by simpa [c,NarrowReversalAngles.C] using fl
  obtain ⟨b,h,t,s,w,tp,hit,ord,D,G⟩:=first_actual_history fl' rev (by norm_num [c,NarrowReversalAngles.C])
  have cp:0≤(c:ℝ):=by norm_num [c,NarrowReversalAngles.C]
  have bound:=first_age_bound (show 0<(c:ℝ) by norm_num [c,NarrowReversalAngles.C]) D
  have cap:t<9:=by
    have v:(49/400:ℝ)*t<1:=by simpa [c,NarrowReversalAngles.C] using bound
    exact_mod_cast (show (t:ℝ)<9 by linarith only [v])
  obtain ⟨p,q,H⟩:=table_realizable cp D
  let k:Fin 8:=⟨t-1,by omega⟩
  have e:k.val+1=t:=by dsimp [k];omega
  have ok:=NarrowReversalAngles.checked k p q
  rw [e] at ok
  have g:=angular_sound (cp.trans D.center) D.mass_pos.le (by simpa [SymbolicAncestor.eval,sub_eq_add_neg] using G) H _ _ 0 1 (by norm_num) (by exact_mod_cast D.theta_pos.le) (by exact_mod_cast D.theta_lt.le) (by norm_num) ok
  obtain ⟨v,mem,a,d⟩:=g
  unfold NarrowReversalAngles.bands at mem
  split at mem
  · have angle:(lowerAngle:ℝ)≤θ b h s ∧ θ b h s≤upperAngle:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> norm_num [lowerAngle,upperAngle] at a d ⊢ <;> constructor <;> linarith only [a,d]
    have val:49/400≤z b h s:=by simpa [c,NarrowReversalAngles.C] using D.center
    have data:FirstFanData (49/400) (θ b h s) (z b h s) (mass b h) 4:=by simpa [c,NarrowReversalAngles.C] using D
    have R:=H lowerAngle upperAngle (by norm_num [lowerAngle]) angle.1 angle.2 (by norm_num [upperAngle])
    refine ⟨b,h,s,w,hit,by simpa only [Nat.add_assoc] using ord,data,enclose ?_ ?_ val R⟩
    · simpa only [lowerAngle,Rat.cast_div,Rat.cast_ofNat] using angle.1
    · simpa only [upperAngle,Rat.cast_div,Rat.cast_ofNat] using angle.2
  · simp at mem
#print axioms boxed_first_reversal
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

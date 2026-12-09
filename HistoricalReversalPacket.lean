import PrimitivePhaseLock
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.enclose from FirstReversalParameterBox
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.code_one MinkowskiSeparation.MixedGrowth.Chords.BirthFan.code_two from PrimitiveReversalPacket
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
structure HistoryPacket (b h:ℕ) (s:Bool):Prop where
  packet:ReversalPacket b h s
  earlier:orderedRow (b+1)
  rows:∀a d:ℚ,0≤(a:ℝ) → (a:ℝ)≤θ b h s → θ b h s≤d → (d:ℝ)≤1 → admissibleRows a d (z b h s) (mass b h)
theorem history_packet_at_first_reversal (fl:floorBound (49/400)) (rev:reversedRow):∃b h:ℕ,∃s:Bool,HistoryPacket b h s:=by
  let c:=NarrowReversalAngles.C
  have fl':floorBound (c:ℝ):=by simpa [c,NarrowReversalAngles.C] using fl
  obtain ⟨b,h,t,s,w,tp,hit,ord,D,G⟩:=first_actual_history fl' rev (by norm_num [c,NarrowReversalAngles.C])
  have earlier:=ord (b+1) (by omega)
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
  · have late:=edge_late hit
    unfold level at late
    have val:49/400≤z b h s:=by simpa [c,NarrowReversalAngles.C] using D.center
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · have L:(13971:ℝ)/16384 ≤ θ b h s:=by simpa only [Prod.fst,Rat.cast_div,Rat.cast_ofNat] using a
      have U:θ b h s ≤ 13973/16384:=by simpa only [Prod.snd,Rat.cast_div,Rat.cast_ofNat] using d
      have lo:(13971:ℝ)/16384 ≤ θ b h s:=by linarith only [L]
      have hi:θ b h s ≤ 6993/8192:=by linarith only [U]
      refine ⟨b,h,s,⟨w,hit,MinkowskiSeparation.MixedGrowth.Chords.BirthFan.enclose lo hi val ?_,Or.inl ⟨MinkowskiSeparation.MixedGrowth.Chords.BirthFan.code_one s (by omega) L U,?_⟩⟩,earlier,?_⟩
      · exact H (13971/16384) (6993/8192) (by norm_num) (by push_cast;exact lo) (by push_cast;exact hi) (by norm_num)
      · exact H (13971/16384) (13973/16384) (by norm_num) (by push_cast;exact L) (by push_cast;exact U) (by norm_num)
      · exact H
    · have L:(13981:ℝ)/16384 ≤ θ b h s:=by simpa only [Prod.fst,Rat.cast_div,Rat.cast_ofNat] using a
      have U:θ b h s ≤ 6993/8192:=by simpa only [Prod.snd,Rat.cast_div,Rat.cast_ofNat] using d
      have lo:(13971:ℝ)/16384 ≤ θ b h s:=by linarith only [L]
      have hi:θ b h s ≤ 6993/8192:=by linarith only [U]
      refine ⟨b,h,s,⟨w,hit,MinkowskiSeparation.MixedGrowth.Chords.BirthFan.enclose lo hi val ?_,Or.inr ⟨MinkowskiSeparation.MixedGrowth.Chords.BirthFan.code_two s (by omega) L U,?_⟩⟩,earlier,?_⟩
      · exact H (13971/16384) (6993/8192) (by norm_num) (by push_cast;exact lo) (by push_cast;exact hi) (by norm_num)
      · exact H (13981/16384) (6993/8192) (by norm_num) (by push_cast;exact L) (by push_cast;exact U) (by norm_num)
      · exact H
  · simp at mem

theorem HistoryPacket.history {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (n:ℕ) (room:n≤b):
    fullHistory (49/400) (z b h s) (mass b h) n 1
      ((⟨1,-1,-1⟩:SymbolicAncestor).eval (θ b h s)) ((⟨0,1,1⟩:SymbolicAncestor).eval (θ b h s)):=by
  have w:=D.packet.window
  have sg:=((edgeAt_iff w s 4).mp D.packet.edge).1
  obtain ⟨wl,wh⟩:=w
  rw [pow_succ] at wl wh
  have gr:=full_actual fl s D.packet.window D.earlier sg n b h 1 room (by omega) (by omega) (by omega)
  have pars:=parent_vectors D.packet.window s
  simp only [SymbolicAncestor.eval,Rat.cast_one,Rat.cast_zero,Rat.cast_neg,one_mul,zero_add,neg_one_mul,←sub_eq_add_neg]
  cases s
  · obtain ⟨l,r⟩:=pars
    change vectorAt b h (5+b) (h+1) false=_ at l
    change vectorAt b h (5+b) h false=_ at r
    rw [←l,←r];exact full_history_swap n 1 _ _ gr
  · obtain ⟨l,r⟩:=pars
    change vectorAt b h (5+b) h true=_ at l
    change vectorAt b h (5+b) (h+1) true=_ at r
    rw [←l,←r];exact gr

#print axioms history_packet_at_first_reversal
#print axioms HistoryPacket.history
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

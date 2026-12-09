import ReversalModularResidual
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.enclose from FirstReversalParameterBox
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.oneBits MinkowskiSeparation.MixedGrowth.Chords.BirthFan.twoBits MinkowskiSeparation.MixedGrowth.Chords.BirthFan.flipBits from FirstReversalResidues
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def signedAnchor (h:ℕ) (s:Bool):ℤ:=if s then anchor h else -(anchor h:ℤ)

private theorem code_one {b h:ℕ} (s:Bool) (room:13 ≤ 5+b)
    (lo:(13971:ℝ)/16384 ≤ θ b h s) (hi:θ b h s ≤ 13973/16384):
    signedAnchor h s ≡ 1089 [ZMOD 16384]:=by
  cases s
  · have E:=(complementary b h false).1
    change θ b h true=1-θ b h false at E
    have R:=suffix_of_band (b:=b) (h:=h) (a:=1-13973/16384) (d:=1-13971/16384) (MinkowskiSeparation.MixedGrowth.Chords.BirthFan.flipBits MinkowskiSeparation.MixedGrowth.Chords.BirthFan.oneBits) room
      (by push_cast;linarith only [E,hi]) (by push_cast;linarith only [E,lo]) (by decide +kernel)
    change h%8192=7647 at R
    change -((2*h+1:ℕ):ℤ)%16384=1089
    omega
  · have R:=suffix_of_band (b:=b) (h:=h) (a:=13971/16384) (d:=13973/16384) MinkowskiSeparation.MixedGrowth.Chords.BirthFan.oneBits room
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hi) (by decide +kernel)
    change h%8192=544 at R
    change ((2*h+1:ℕ):ℤ)%16384=1089
    omega

private theorem code_two {b h:ℕ} (s:Bool) (room:11 ≤ 5+b)
    (lo:(13981:ℝ)/16384 ≤ θ b h s) (hi:θ b h s ≤ 6993/8192):
    signedAnchor h s ≡ 2113 [ZMOD 4096]:=by
  cases s
  · have E:=(complementary b h false).1
    change θ b h true=1-θ b h false at E
    have R:=suffix_of_band (b:=b) (h:=h) (a:=1-6993/8192) (d:=1-13981/16384) (MinkowskiSeparation.MixedGrowth.Chords.BirthFan.flipBits MinkowskiSeparation.MixedGrowth.Chords.BirthFan.twoBits) room
      (by push_cast;linarith only [E,hi]) (by push_cast;linarith only [E,lo]) (by decide +kernel)
    change h%2048=991 at R
    change -((2*h+1:ℕ):ℤ)%4096=2113
    omega
  · have R:=suffix_of_band (b:=b) (h:=h) (a:=13981/16384) (d:=6993/8192) MinkowskiSeparation.MixedGrowth.Chords.BirthFan.twoBits room
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hi) (by decide +kernel)
    change h%2048=1056 at R
    change ((2*h+1:ℕ):ℤ)%4096=2113
    omega

def admissibleRows (a d:ℚ) (z M:ℝ):Prop:=∀v∈fanTable (49/400) 4 false false a d,v.holds z M
structure ReversalPacket (b h:ℕ) (s:Bool):Prop where
  window:inner b h
  edge:edgeAt b h s 4
  box:ParameterBox (θ b h s) (z b h s) (mass b h)
  branch:(signedAnchor h s ≡ 1089 [ZMOD 16384] ∧ admissibleRows (13971/16384) (13973/16384) (z b h s) (mass b h)) ∨
    (signedAnchor h s ≡ 2113 [ZMOD 4096] ∧ admissibleRows (13981/16384) (6993/8192) (z b h s) (mass b h))

theorem packet_at_first_reversal (fl:floorBound (49/400)) (rev:reversedRow):∃b h:ℕ,∃s:Bool,ReversalPacket b h s:=by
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
  · have late:=edge_late hit
    unfold level at late
    have val:49/400≤z b h s:=by simpa [c,NarrowReversalAngles.C] using D.center
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · have L:(13971:ℝ)/16384 ≤ θ b h s:=by simpa only [Prod.fst,Rat.cast_div,Rat.cast_ofNat] using a
      have U:θ b h s ≤ 13973/16384:=by simpa only [Prod.snd,Rat.cast_div,Rat.cast_ofNat] using d
      have lo:(13971:ℝ)/16384 ≤ θ b h s:=by linarith only [L]
      have hi:θ b h s ≤ 6993/8192:=by linarith only [U]
      refine ⟨b,h,s,w,hit,MinkowskiSeparation.MixedGrowth.Chords.BirthFan.enclose lo hi val ?_,Or.inl ⟨code_one s (by omega) L U,?_⟩⟩
      · exact H (13971/16384) (6993/8192) (by norm_num) (by push_cast;exact lo) (by push_cast;exact hi) (by norm_num)
      · exact H (13971/16384) (13973/16384) (by norm_num) (by push_cast;exact L) (by push_cast;exact U) (by norm_num)
    · have L:(13981:ℝ)/16384 ≤ θ b h s:=by simpa only [Prod.fst,Rat.cast_div,Rat.cast_ofNat] using a
      have U:θ b h s ≤ 6993/8192:=by simpa only [Prod.snd,Rat.cast_div,Rat.cast_ofNat] using d
      have lo:(13971:ℝ)/16384 ≤ θ b h s:=by linarith only [L]
      have hi:θ b h s ≤ 6993/8192:=by linarith only [U]
      refine ⟨b,h,s,w,hit,MinkowskiSeparation.MixedGrowth.Chords.BirthFan.enclose lo hi val ?_,Or.inr ⟨code_two s (by omega) L U,?_⟩⟩
      · exact H (13971/16384) (6993/8192) (by norm_num) (by push_cast;exact lo) (by push_cast;exact hi) (by norm_num)
      · exact H (13981/16384) (6993/8192) (by norm_num) (by push_cast;exact L) (by push_cast;exact U) (by norm_num)
  · simp at mem
#print axioms packet_at_first_reversal
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

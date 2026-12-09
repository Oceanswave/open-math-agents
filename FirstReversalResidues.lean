import ReversalIndexSuffix
import NarrowReversalAngles
import ThreeReversalAngles
import NinthReversalAngles
import FullHistorySeparation
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem suffix_of_band {b h:ℕ} {a d:ℚ} (w:List Bool) (room:w.length≤5+b)
    (lo:(a:ℝ)≤θ b h true) (hi:θ b h true≤(d:ℝ))
    (ok:certifyBits a d w ⟨1,-1,-1⟩ ⟨0,1,1⟩=true):h%2^w.length=bitsNumber w:=by
  rw [←true_ratio _ _ _ room]
  simpa only [SymbolicAncestor.eval,Rat.cast_one,Rat.cast_neg,Rat.cast_zero,zero_add,one_mul,neg_one_mul,sub_eq_add_neg]
    using bits_sound lo hi w ⟨1,-1,-1⟩ ⟨0,1,1⟩ ok

private theorem narrow_shape {t:ℕ} {p q:Bool} {x:ℝ} (H:inBands x (NarrowReversalAngles.bands t p q)):
    t=4 ∧ (x∈Icc ((13971:ℝ)/16384) (13973/16384) ∨ x∈Icc ((13981:ℝ)/16384) (6993/8192)):=by
  obtain ⟨v,mem,l,r⟩:=H
  unfold NarrowReversalAngles.bands at mem
  split at mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨rfl,Or.inl ⟨by simpa only [Prod.fst,Rat.cast_div,Rat.cast_ofNat] using l,by simpa only [Prod.snd,Rat.cast_div,Rat.cast_ofNat] using r⟩⟩
    · exact ⟨rfl,Or.inr ⟨by simpa only [Prod.fst,Rat.cast_div,Rat.cast_ofNat] using l,by simpa only [Prod.snd,Rat.cast_div,Rat.cast_ofNat] using r⟩⟩
  · simp at mem

private def oneBits:List Bool:=[false,false,false,false,false,true,false,false,false,true,false,false,false]
private def twoBits:List Bool:=[false,false,false,false,false,true,false,false,false,false,true]
private def flipBits (w:List Bool):List Bool:=w.map (!·)

theorem narrow_residues (all_:floorBound (49/400)) (rev:reversedRow):
    ∃b h:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s 4 ∧ (∀r<b+5,orderedRow r) ∧
    ((s=true ∧ (h%8192=544 ∨ h%2048=1056)) ∨ (s=false ∧ (h%8192=7647 ∨ h%2048=991))):=by
  obtain ⟨b,h,t,s,w,edge,ord,p,q,H⟩:=NarrowReversalAngles.actual (by simpa [NarrowReversalAngles.C] using all_) rev
  obtain ⟨rfl,v⟩:=narrow_shape H
  have late:=edge_late edge
  unfold level at late
  refine ⟨b,h,s,w,edge,(by simpa only [Nat.add_assoc] using ord),?_⟩
  cases s
  · right;refine ⟨rfl,?_⟩
    have E:= (complementary b h false).1
    change θ b h true=1-θ b h false at E
    rcases v with ⟨lo,hi⟩|⟨lo,hi⟩
    · left
      apply suffix_of_band (a:=1-13973/16384) (d:=1-13971/16384) (flipBits oneBits)
      · change 13≤5+b;omega
      · push_cast;linarith only [E,hi]
      · push_cast;linarith only [E,lo]
      · decide +kernel
    · right
      apply suffix_of_band (a:=1-6993/8192) (d:=1-13981/16384) (flipBits twoBits)
      · change 11≤5+b;omega
      · push_cast;linarith only [E,hi]
      · push_cast;linarith only [E,lo]
      · decide +kernel
  · left;refine ⟨rfl,?_⟩
    rcases v with ⟨lo,hi⟩|⟨lo,hi⟩
    · left;apply suffix_of_band (a:=13971/16384) (d:=13973/16384) oneBits
      · change 13≤5+b;omega
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using lo
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using hi
      · decide +kernel
    · right;apply suffix_of_band (a:=13981/16384) (d:=6993/8192) twoBits
      · change 11≤5+b;omega
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using lo
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using hi
      · decide +kernel

theorem ages_at_ninth (fl:floorBound (1/9)) (rev:reversedRow):
    ∃b h t:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s t ∧ (∀r<b+1+t,orderedRow r) ∧ (t=4 ∨ t=5 ∨ t=6):=by
  obtain ⟨b,h,t,s,w,edge,ord,p,q,x,mem,_,_⟩:=NinthReversalAngles.actual (by simpa [NinthReversalAngles.C] using fl) rev
  refine ⟨b,h,t,s,w,edge,ord,?_⟩
  unfold NinthReversalAngles.bands at mem
  split at mem <;> simp_all

theorem ages_at_three (fl:floorBound (3/25)) (rev:reversedRow):
    ∃b h t:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s t ∧ (∀r<b+1+t,orderedRow r) ∧ (t=4 ∨ t=5):=by
  obtain ⟨b,h,t,s,w,edge,ord,p,q,x,mem,_,_⟩:=ThreeReversalAngles.actual (by simpa [ThreeReversalAngles.C] using fl) rev
  refine ⟨b,h,t,s,w,edge,ord,?_⟩
  unfold ThreeReversalAngles.bands at mem
  split at mem <;> simp_all

theorem rational_or_residues {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    (∃p q:ℕ,2^11432737<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃b h:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s 4 ∧ (∀r<b+5,orderedRow r) ∧
      ((s=true ∧ (h%8192=544 ∨ h%2048=1056)) ∨ (s=false ∧ (h%8192=7647 ∨ h%2048=991))):=by
  have rev:reversedRow:=by
    by_contra none
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>none (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
  by_cases fl:floorBound (49/400)
  · exact Or.inr (narrow_residues fl rev)
  left
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (c:=49/400) (by norm_num) (fun all_=>False.elim (fl all_)) hf rev
  refine ⟨p,q,?_,cop,win,by linarith only [hit]⟩
  have huge:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
  by_contra! bounded
  have base:=Jump.global11432737 hf pp pq cop (huge.trans large) bounded
  have g:=(div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos qp))).mp base
  linarith only [hit,g]
#print axioms suffix_of_band
#print axioms narrow_residues
#print axioms ages_at_ninth
#print axioms ages_at_three
#print axioms rational_or_residues
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

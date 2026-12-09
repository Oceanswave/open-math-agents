import QuadrillionPhaseAudit
import OrientedRationalBarrier
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def descendantFloor:ℚ:=132/1073
private abbrev side (p:Bool) (k:ℕ):Inequality:=if p then oldCut descendantFloor locusLower locusUpper k else newCut descendantFloor locusLower locusUpper k
private def criticalProbe:SymbolicAncestor:=symPath ⟨1,-1,-1⟩ ⟨0,1,1⟩ [true,false,false,false,false,true,true,true,true]
private def probeCut (sg:Bool):Inequality:=criticalProbe.signedCut descendantFloor locusLower locusUpper (if sg then 1 else -1)
private def rows (p q r sg:Bool):List Inequality:=[side p 0,side q 6,oppositeCut descendantFloor locusLower locusUpper r,probeCut sg]++reversalBounds
private def ix:Bool→Bool→Bool→Bool→ℕ×ℕ×ℕ
  | false,false,false,false=>(0,2,6)
  | false,false,false,true=>(1,0,3)
  | false,false,true,false=>(2,0,4)
  | false,false,true,true=>(1,0,3)
  | false,true,false,false=>(0,1,5)
  | false,true,false,true=>(0,1,5)
  | false,true,true,false=>(0,1,2)
  | false,true,true,true=>(0,1,2)
  | true,false,false,false=>(2,0,3)
  | true,false,false,true=>(1,2,3)
  | true,false,true,false=>(0,2,7)
  | true,false,true,true=>(0,2,7)
  | true,true,false,false=>(1,0,3)
  | true,true,false,true=>(2,1,5)
  | true,true,true,false=>(1,0,3)
  | true,true,true,true=>(0,2,7)
private theorem incompatible_rows:∀p q r sg:Bool,let t:=ix p q r sg;let a:=rows p q r sg
    incompatible (a[t.1]?.getD ⟨0,0,0⟩) (a[t.2.1]?.getD ⟨0,0,0⟩) (a[t.2.2]?.getD ⟨0,0,0⟩)=true:=by decide +kernel

theorem descendant_floor_excludes_reversal (fl:floorBound descendantFloor):¬reversedRow:=by
  intro rev
  have weak:floorBound (49/400):=fun k j L U=>(show (49/400:ℝ) ≤ (descendantFloor:ℝ) by norm_num [descendantFloor]).trans (fl k j L U)
  obtain ⟨b,h,s,D⟩:=history_packet_at_first_reversal weak rev
  obtain ⟨lo,hi⟩:=confined_history_angle weak D
  have lp:0 ≤ (locusLower:ℝ):=by norm_num [locusLower]
  have up:(locusUpper:ℝ) ≤ 1:=by norm_num [locusUpper]
  have zp:0 ≤ z b h s:=by linarith only [D.packet.box.dispLow]
  have mp:0 ≤ mass b h:=by linarith only [D.packet.box.massLow]
  let good:ℕ→Prop:=fun k=>∃p:Bool,(side p k).holds (z b h s) (mass b h)
  have A (k:ℕ):good k:=by
    rcases le_abs.mp (fan_error_floor fl D.packet.window s k) with plus|minus
    · exact ⟨true,oldCut_valid zp mp (lp.trans lo) lo hi plus⟩
    · exact ⟨false,newCut_valid zp mp lp lo hi (by linarith only [minus])⟩
  obtain ⟨p,P⟩:=A 0
  obtain ⟨q,Q⟩:=A 6
  have F:=fan_error_floor fl D.packet.window (!s) 0
  obtain ⟨tx,zx⟩:=complementary b h s
  rw [tx,zx] at F
  obtain ⟨r,R⟩:∃r:Bool,(oppositeCut descendantFloor locusLower locusUpper r).holds (z b h s) (mass b h):=by
    rcases le_abs.mp F with plus|minus
    · exact ⟨true,opposite_valid zp mp lo hi up true plus⟩
    · exact ⟨false,opposite_valid zp mp lo hi up false (by change _ ≤ _;linarith only [minus])⟩
  have raw:=(forward_at_birth fl s D.packet.window) [true,false,false,false,false,true,true,true,true]
  change (criticalProbe.eval (θ b h s)).absGood (descendantFloor:ℝ) (z b h s) (mass b h) at raw
  obtain ⟨sg,B⟩:∃sg:Bool,(probeCut sg).holds (z b h s) (mass b h):=by
    rcases le_abs.mp raw.2 with plus|minus
    · refine ⟨true,signed_cut_valid lo hi zp mp raw.1 ?_⟩
      simpa [SymbolicAncestor.eval] using plus
    · refine ⟨false,signed_cut_valid lo hi zp mp raw.1 ?_⟩
      simpa [SymbolicAncestor.eval] using minus
  have valid:∀e∈rows p q r sg,e.holds (z b h s) (mass b h):=by
    intro e E
    simp only [rows,List.cons_append,List.nil_append,List.mem_cons] at E
    rcases E with rfl|rfl|rfl|rfl|other
    · exact P
    · exact Q
    · exact R
    · exact B
    · exact reversalBounds_valid D.packet.box _ other
  exact incompatible_sound (incompatible_rows p q r sg) (holds_index valid _) (holds_index valid _) (holds_index valid _)

theorem descendant_frontier_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃p q:ℕ,2^18293230<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      1073*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<132:=by
  have rev:reversedRow:=by
    by_contra no
    exact extra (five_iff_no_reversed_edge.mpr fun n i e=>no (integer_row_adjacent.mpr ⟨n,i,e⟩))
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (c:=descendantFloor) (by norm_num [descendantFloor])
    descendant_floor_excludes_reversal hf rev
  have huge:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  change _<(descendantFloor:ℝ) at hit
  norm_num [descendantFloor] at hit
  exact ⟨p,q,outside_checked_denominators hf cop win (huge.trans large) (by linarith only [hit]),cop,win,by linarith only [hit]⟩

#print axioms descendant_floor_excludes_reversal
#print axioms descendant_frontier_witness
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

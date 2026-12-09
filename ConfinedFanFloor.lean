import TrillionOddPart
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def confinedFloor:ℚ:=242/1967
private abbrev side (p:Bool) (k:ℕ):Inequality:=if p then oldCut confinedFloor locusLower locusUpper k else newCut confinedFloor locusLower locusUpper k
private def rows (p q r:Bool):List Inequality:=[side p 0,side q 6,oppositeCut confinedFloor locusLower locusUpper r]++reversalBounds
private def ix:Bool→Bool→Bool→ℕ×ℕ×ℕ
  | false,false,false=>(0,2,5)
  | false,false,true=>(2,0,3)
  | false,true,false=>(0,1,4)
  | false,true,true=>(0,1,2)
  | true,false,false=>(0,1,2)
  | true,false,true=>(0,2,6)
  | true,true,false=>(2,1,4)
  | true,true,true=>(0,2,6)
private theorem incompatible_rows:∀p q r:Bool,let t:=ix p q r;let a:=rows p q r
    incompatible (a[t.1]?.getD ⟨0,0,0⟩) (a[t.2.1]?.getD ⟨0,0,0⟩) (a[t.2.2]?.getD ⟨0,0,0⟩)=true:=by decide +kernel

theorem confined_floor_excludes_reversal (fl:floorBound confinedFloor):¬reversedRow:=by
  intro rev
  have weak:floorBound (49/400):=fun k j L U=>(show (49/400:ℝ) ≤ (confinedFloor:ℝ) by norm_num [confinedFloor]).trans (fl k j L U)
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
  obtain ⟨r,R⟩:∃r:Bool,(oppositeCut confinedFloor locusLower locusUpper r).holds (z b h s) (mass b h):=by
    rcases le_abs.mp F with plus|minus
    · exact ⟨true,opposite_valid zp mp lo hi up true plus⟩
    · exact ⟨false,opposite_valid zp mp lo hi up false (by change _ ≤ _;linarith only [minus])⟩
  have valid:∀e∈rows p q r,e.holds (z b h s) (mass b h):=by
    intro e E
    simp only [rows,List.cons_append,List.nil_append,List.mem_cons] at E
    rcases E with rfl|rfl|rfl|other
    · exact P
    · exact Q
    · exact R
    · exact reversalBounds_valid D.packet.box _ other
  exact incompatible_sound (incompatible_rows p q r) (holds_index valid _) (holds_index valid _) (holds_index valid _)

#print axioms confined_floor_excludes_reversal
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

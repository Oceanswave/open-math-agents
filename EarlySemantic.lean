import RepProjection
import FirstSlices
import TopUnion
import FinitePartition
open private PrimeFourthUniversal.Cross.first_bit PrimeFourthUniversal.Cross.end_bit from FirstSlices
open private PrimeFourthUniversal.Cross.Top.sliced_bit from TopUnion
namespace PrimeFourthUniversal.Cross.EarlySemantic
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount
open scoped Classical

noncomputable def hits (l n : ℕ) := ((range n).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(l+i)+87))).card

theorem append (l a b : ℕ) : hits l (a+b)=hits l a+hits (l+a) b := by
  unfold hits
  simpa only [Nat.add_assoc] using NoeFiniteCounts.split (fun i=>OMA.S_oeis_a121571.Rep (240*(l+i)+87)) a b

private theorem low_pair {q bound : ℕ} (c : certified 71 bound) (lim : q < bound) (pos : q < Compact.base 71)
    (size : 240*q+87 ≤ 340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+87) ↔ (whole FullCountInput.inputs.reverse 6).testBit q=true := by
  have off:=Cross.read_bit c q lim
  simp only [readWord,Nat.testBit_shiftLeft,decide_eq_false (not_le.mpr pos),Bool.false_and,FullCountInput.same] at off
  rw [Net.Segment.pair_rep (j:=6) (k:=71) (by decide) size (by decide +kernel),←off]
  simp

theorem first_count {s w b : ℕ} (pos : 0 < s) (ww : w ≤ s) (top : s ≤ Compact.base 71)
    (cap : s ≤ b) (max_ : 240*b+87 ≤ 340250525752) (size : s < 4294967295) (c : certified 71 b) :
    hits 0 s=ones s (firstPart 6 s w) := by
  apply Net.Segment.card_model (w:=firstPart 6 s w) (cap_fit _ _) size
  intro i hi
  rw [PrimeFourthUniversal.Cross.first_bit (j:=6) pos ww hi,Nat.zero_add]
  exact (low_pair (q:=i) c (by omega) (by omega) (by omega)).symm

theorem next_count {s w b : ℕ} (pos : 0 < s) (ww : w ≤ s) (top : s+w ≤ Compact.base 71)
    (cap : s+w ≤ b) (max_ : 240*b+87 ≤ 340250525752) (size : w < 4294967295) (c : certified 71 b) :
    hits s w=ones w (ending 6 s w) := by
  apply Net.Segment.card_model (w:=ending 6 s w) (cap_fit _ _) size
  intro i hi
  rw [PrimeFourthUniversal.Cross.end_bit (j:=6) pos ww hi]
  exact (low_pair (q:=s+i) c (by omega) (by omega) (by omega)).symm

theorem high_count {s w b : ℕ} (within : s+w ≤ b) (bound : 240*b+87 ≤ 340250525752)
    (left : Compact.base 6 ≤ s) (right : Compact.base 71 ≤ s) (size : w < 4294967295)
    (c6 : certified 6 b) (c71 : certified 71 b) :
    hits s w=ones w (Top.bothAt 6 71 b s w) := by
  apply Net.Segment.card_model (w:=Top.bothAt 6 71 b s w) (cap_fit _ _) size
  intro i hi
  rw [Top.bothAt,cap_bit,decide_eq_true hi,Bool.and_true,unionWord_eq,Nat.testBit_or,
    PrimeFourthUniversal.Cross.Top.sliced_bit (by decide) left within hi c6,
    PrimeFourthUniversal.Cross.Top.sliced_bit (by decide) right within hi c71,FullCountInput.same,Bool.or_eq_true]
  exact (Net.Segment.pair_rep (Q:=s+i) (r:=87) (j:=6) (k:=71) (by decide) (by omega) (by decide +kernel)).symm

theorem missing (N v : ℕ) (count : hits 0 N=v) :
    ((range N).filter (fun i=>¬OMA.S_oeis_a121571.Rep (240*i+87))).card=N-v := by
  have eq:=card_filter_add_card_filter_not (s:=range N) (fun i=>OMA.S_oeis_a121571.Rep (240*i+87))
  simp only [hits,Nat.zero_add] at count
  rw [count,card_range] at eq
  omega
end PrimeFourthUniversal.Cross.EarlySemantic


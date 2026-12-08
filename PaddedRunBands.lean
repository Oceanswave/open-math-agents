import OverlappingRunBands
namespace FourthKernel.RunStatistics
open OMA.S_oeis_a121571

def padWord (w width extra:ℕ):ℕ:=w ||| ((2^extra-1) <<< width)

theorem raise_band {r l b e w:ℕ} (at_:l≤b) (ends:b≤e) (h:Band r l b w):
    Band r l e (padWord w (b-l) (e-b)):=by
  constructor
  · intro j je
    by_cases early:j<b
    · rw [h.1 j early]
      by_cases ge:l≤j
      · have no:¬b-l≤j-l:=by omega
        simp only [padWord,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false no,Bool.false_and,Bool.or_false]
      · simp only [ge,false_and]
    · have seen:=h.2 j (by omega)
      have lo:l≤j:=by omega
      have shift:b-l≤j-l:=by omega
      have take:j-l-(b-l)<e-b:=by omega
      simp only [padWord,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
        decide_eq_true shift,decide_eq_true take,Bool.and_true,Bool.or_true,lo,seen,true_and]
  · exact fun j hi=>h.2 j (ends.trans hi)
#print axioms raise_band
end FourthKernel.RunStatistics


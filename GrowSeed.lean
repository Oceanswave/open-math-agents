import GrowBands
import WideCorrect
namespace PrimeFourthCover.Grow
open Finset PrimeFourthWide PrimeFourthChunks
def bitsCheck (cap K : ℕ) (ds : List ℕ) (hints : Table) : Bool :=
  let tbl := tableWide cap K ds
  (List.range hints.length).all fun k => (row hints k).all fun b =>
    let mask := (1 <<< (b.2+1-b.1))-1
    decide (k≤K ∧ b.2<cap) && (((tbl[k]?.getD 0 >>> b.1) &&& mask)==mask)

private theorem mask_range {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem bits_valid {cap K : ℕ} (cp : 0<cap) (ds : List ℕ) (hints : Table)
    (ok : bitsCheck cap K ds hints=true) : Valid ds hints := by
  intro k b mem q lo hi
  have bounds : k<hints.length := by
    by_contra! bad
    simp [row,List.getElem?_eq_none bad] at mem
  have pass := List.all_eq_true.mp (List.all_eq_true.mp ok k (List.mem_range.mpr bounds)) b mem
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨allow,capb⟩ := of_decide_eq_true left
  have hit := mask_range ((beq_iff_eq.mp right)) lo (by omega : q<b.1+(b.2+1-b.1))
  rw [table_correct cap K ds cp allow,segment_bit] at hit
  simpa only [zero_mul,zero_add] using (Bool.and_eq_true_iff.mp hit).2
def w40 : List ℕ := [5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
def hints40 : Table := [[],[],[],[],[],[],[],[],[],[(3570396,3884464),(4125174,12705559)],[(2094317,17676433)],[(1796974,21426201)],[(1664574,24121802)],[(1625470,26421969)],[(1737921,28538910)],[(2020438,30315431)],[(2258117,31676497)],[(2625876,32918218)],[(3211149,34043492)],[(3819727,35266542)],[(4550860,35963094)],[(5247412,36694227)],[(6470462,37302805)],[(7595736,37888078)],[(8837457,38255837)],[(10198523,38493516)],[(11975044,38776033)],[(14091985,38888484)],[(16392152,38849380)],[(19087753,38716980)],[(22837521,38419637)],[(27808395,36388780),(36629490,36943558)],[],[],[],[],[],[],[],[],[]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
def verified40 : bitsCheck 40513955 31 w40 hints40=true := by decide +kernel
theorem known40 : Valid w40 hints40 := bits_valid (by decide) w40 hints40 verified40
end PrimeFourthCover.Grow

import PureBridge
import GrowResult
namespace PrimeFourthUniversal.Mixed
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthWindows PrimeFourthWide PrimeFourthBand PrimeFourthChunks FullCountInput
open scoped Classical

private theorem trim_inputs (b : ℕ) (ds : List ℕ) (k q : ℕ) (small : q<b) :
    (whole (ds.filter (fun d => decide (d<b))) k).testBit q=(whole ds k).testBit q := by
  induction ds generalizing k q with
  | nil => rfl
  | cons d ds ih =>
    by_cases use : d<b
    · simp only [List.filter_cons,decide_eq_true use,if_true]
      cases k with
      | zero => exact ih 0 q small
      | succ k =>
        simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,ih _ _ small,ih _ _ (lt_of_le_of_lt (Nat.sub_le _ _) small)]
    · simp only [List.filter_cons,decide_eq_false use,Bool.false_eq_true,if_false]
      cases k with
      | zero => exact ih 0 q small
      | succ k =>
        simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (show ¬d≤q by omega),Bool.false_and,Bool.or_false]
        exact ih _ _ small

def baseTable (b : ℕ) := tableWide b 75 (inputs.reverse.filter (fun d => decide (d<b)))
def unite (tbl : List ℕ) : List (ℕ×ℕ) → ℕ
  | [] => 0
  | (k,h)::ss => (tbl[k]?.getD 0 <<< h) ||| unite tbl ss

theorem combined_bits (tbl : List ℕ) (ss : List (ℕ×ℕ)) (q : ℕ) :
    (unite tbl ss).testBit q=true ↔ ∃ k h,(k,h)∈ss ∧ h≤q ∧ (tbl[k]?.getD 0).testBit (q-h)=true := by
  induction ss with
  | nil => simp [unite]
  | cons a ss ih =>
    rcases a with ⟨j,s⟩
    simp only [unite,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (⟨lo,hit⟩|⟨k,h,mem,fit,bit⟩)
      · exact ⟨j,s,Or.inl ⟨rfl,rfl⟩,lo,hit⟩
      · exact ⟨k,h,Or.inr mem,fit,bit⟩
    · rintro ⟨k,h,(⟨rfl,rfl⟩|mem),fit,bit⟩
      · exact Or.inl ⟨fit,bit⟩
      · exact Or.inr ⟨k,h,mem,fit,bit⟩

def lowWord (b r : ℕ) := capWord (unite (baseTable b) (options r)) b
theorem low_bits {b r q : ℕ} (pos : 0<b) (qr : q<b) (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (lowWord b r).testBit q=true := by
  rw [lowWord,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qr,Bool.and_true,combined_bits,option_whole small lim]
  have bit (k h : ℕ) (inOpts : (k,h)∈options r) :
      ((baseTable b)[k]?.getD 0).testBit (q-h)=(whole weights k).testBit (q-h) := by
    have le := (options_mem.mp inOpts).1
    have qh : q-h<b := (Nat.sub_le _ _).trans_lt qr
    rw [baseTable,table_correct _ _ _ pos le,segment_bit]
    simp only [zero_mul,zero_add,decide_eq_true qh,Bool.true_and]
    rw [same]
    exact trim_inputs _ _ _ _ qh
  constructor <;> rintro ⟨k,h,mem,le,hit⟩ <;> refine ⟨k,h,mem,le,?_⟩
  · rwa [bit k h mem]
  · rwa [←bit k h mem]

private theorem zero_rep : OMA.S_oeis_a121571.Rep 0 := ⟨∅,by simp,by simp⟩
theorem counted {r b k h start : ℕ} (pos : 0<b) (small : r<240) (lim : 240*b+r≤340250525752)
    (opt : (k,h)∈options r) (low : start+h≤b) (above : ∀ q,start≤q → q≤1417710523 → Reach k q) :
    missed r=b-ones b (lowWord b r) := by
  have size : lowWord b r<2^b := by
    rw [lowWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (P:=fun q => OMA.S_oeis_a121571.Rep (240*q+r)) b 0 (lowWord b r)
    (by simpa using size) (by omega) (fun q qr => by simpa using low_bits pos qr small (by omega))
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
      ¬OMA.S_oeis_a121571.Rep (240*q+r)))=(range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r)) := by
    ext q; simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,cap,_,no⟩
      refine ⟨?_,no⟩
      by_contra! high
      exact no (from_reach small cap opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨lo,no⟩
      have nz : 240*q+r≠0 := fun z => no (z ▸ zero_rep)
      exact ⟨by omega,by omega,by omega,no⟩
  unfold missed
  rw [eq]
  simpa only [Nat.sub_zero] using tally
end PrimeFourthUniversal.Mixed

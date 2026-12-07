import CrossExact
import SplitPop
namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide

abbrev Block := ℕ×ℕ
def probe (s : ℕ) (v : Block) (i : ℕ) := if i < s then v.1.testBit i else v.2.testBit (i-s)
def move (w d x : ℕ) := if d < w then capWord x (w-d) <<< d else 0
def upperMove (s w d : ℕ) (v : Block) :=
  if s ≤ d then move w (d-s) v.1 else
    unionWord (capWord ((capWord v.1 s) >>> (s-d)) w) (move w d v.2)
def blockStep (s w d : ℕ) (a v : Block) : Block :=
  (unionWord a.1 (move s d v.1),unionWord a.2 (upperMove s w d v))

theorem cap_bit (x w i : ℕ) : (capWord x w).testBit i=(x.testBit i && decide (i < w)) := by
  rw [cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]

theorem move_bit (w d x i : ℕ) (lo : i < w) : (move w d x).testBit i=(decide (d ≤ i) && x.testBit (i-d)) := by
  by_cases small : d < w
  · rw [move,if_pos small,Nat.testBit_shiftLeft,cap_bit]
    by_cases yes : d ≤ i
    · simp [yes,show i-d < w-d by omega]
    · simp [yes]
  · simp [move,small,show ¬d ≤ i by omega]

theorem step_bit (s w d : ℕ) (a v : Block) (i : ℕ) (small : i < s+w) (half : w ≤ s) :
    probe s (blockStep s w d a v) i=(probe s a i || (decide (d ≤ i) && probe s v (i-d))) := by
  by_cases first : i < s
  · have left : i-d < s := by omega
    simp only [probe,if_pos first,if_pos left,blockStep,unionWord_eq,Nat.testBit_or,move_bit _ _ _ _ first]
  · have ix : i-s < w := by omega
    simp only [probe,if_neg first,blockStep,unionWord_eq,Nat.testBit_or]
    congr 1
    unfold upperMove
    by_cases big : s ≤ d
    · rw [if_pos big,move_bit _ _ _ _ ix,if_pos (by omega : i-d < s),show i-s-(d-s)=i-d by omega]
      have same : (d-s ≤ i-s) ↔ d ≤ i := by omega
      simp only [same]
    · rw [if_neg big,unionWord_eq,Nat.testBit_or,cap_bit,Nat.testBit_shiftRight,cap_bit,move_bit _ _ _ _ ix]
      have base : s-d+(i-s)=i-d := by omega
      rw [base]
      by_cases clear : i-d < s
      · simp [clear,ix,show ¬d ≤ i-s by omega,show d ≤ i by omega]
      · simp [clear,ix,show d ≤ i-s by omega,show d ≤ i by omega,show i-s-d=i-d-s by omega]

def table (s w K : ℕ) (ds : List ℕ) : List Block :=
  ds.foldr (fun d old => old.zipWith (blockStep s w d) ((0,0)::old)) ((1,0)::List.replicate K (0,0))
theorem table_size (s w K : ℕ) (ds : List ℕ) : (table s w K ds).length=K+1 := by
  induction ds with
  | nil => simp [table]
  | cons d ds ih => change (List.zipWith _ (table s w K ds) (_::table s w K ds)).length=_;simp [ih]

theorem table_bit {s w K k i : ℕ} (sp : 0 < s) (half : w ≤ s) (small : i < s+w) (size : k ≤ K) (ds : List ℕ) :
    probe s ((table s w K ds)[k]?.getD (0,0)) i=(whole ds k).testBit i := by
  induction ds generalizing k i with
  | nil =>
    cases k with
    | zero =>
      by_cases h : i < s
      · simp [table,whole,probe,h]
      · have z : (1:ℕ).testBit i=false := Bool.eq_false_iff.mpr (fun t => (by omega : i≠0) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp t))
        simp [table,whole,probe,h,z]
    | succ k => simp [table,whole,probe,List.getElem?_replicate,show k < K by omega]
  | cons d ds ih =>
    let old := table s w K ds
    have l : old.length=K+1 := table_size _ _ _ _
    change probe s ((old.zipWith (blockStep s w d) ((0,0)::old))[k]?.getD (0,0)) i=_
    rw [List.getElem?_eq_getElem (by simp [l];omega),Option.getD_some,List.getElem_zipWith]
    rw [step_bit _ _ _ _ _ _ small half]
    have eq (j : ℕ) (hj : j ≤ K) (t : ℕ) (ht : t < s+w) : probe s old[j] t=(whole ds j).testBit t := by
      have e := ih ht hj
      change probe s (old[j]?.getD (0,0)) t=_ at e
      rwa [List.getElem?_eq_getElem (by omega),Option.getD_some] at e
    rw [eq _ size _ small]
    cases k with
    | zero => simp [whole,probe]
    | succ k =>
      simp only [List.getElem_cons_succ,whole,Nat.testBit_or,Nat.testBit_shiftLeft]
      rw [eq _ (by omega) _ (by omega)]
end PrimeFourthUniversal.Cross

import SplitPop
namespace PrimeFourthWindows.Gaps
inductive Tree where
  | leaf
  | branch (dist : ℕ) (left right : Tree)
  deriving Repr

def width : Tree → ℕ
  | .leaf => 1
  | .branch d l r => max (width l) (d+width r)

def valid : Tree → Bool
  | .leaf => true
  | .branch d l r => decide (width l≤d) && valid l && valid r

def word : Tree → ℕ
  | .leaf => 1
  | .branch d l r => word l ||| (word r <<< d)

def has : Tree → ℕ → Bool
  | .leaf,i => i==0
  | .branch d l r,i => if i < d then has l i else has r (i-d)

def visit (p : ℕ → Bool) : Tree → ℕ → Bool
  | .leaf,i => p i
  | .branch d l r,i => visit p l i && visit p r (i+d)

theorem clear_above (s : Tree) {i : ℕ} (hi : width s≤ i) : (word s).testBit i=false := by
  induction s generalizing i with
  | leaf => cases i <;> simp_all [width,word,Nat.testBit_succ]
  | branch d l r hl hr =>
    have b := max_le_iff.mp hi
    rw [word,Nat.testBit_or,Nat.testBit_shiftLeft,hl b.1,hr (by omega)]
    simp

theorem has_eq (s : Tree) (ok : valid s=true) (i : ℕ) : has s i=(word s).testBit i := by
  induction s generalizing i with
  | leaf => cases i <;> simp [word,has,Nat.testBit_succ]
  | branch d l r hl hr =>
    obtain ⟨⟨len,lv⟩,rv⟩ := by simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using ok
    rw [word,Nat.testBit_or,Nat.testBit_shiftLeft,has]
    by_cases early : i < d
    · simp [early,show ¬ d ≤  i by omega,hl lv]
    · simp [early,show d≤ i by omega,clear_above l (by omega : width l≤ i),hr rv]

theorem visit_sound (s : Tree) (p : ℕ → Bool) {off i : ℕ}
    (all : visit p s off=true) (hit : has s i=true) : p (off+i)=true := by
  induction s generalizing off i with
  | leaf =>
    have z : i=0 := by simpa [has] using hit
    simpa [z,visit] using all
  | branch d l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
    by_cases early : i < d
    · exact hl a (by simpa [has,early] using hit)
    · have use := hr b (by simpa [has,early] using hit : has r (i-d)=true)
      simpa only [show (off+d)+(i-d)=off+i by omega] using use

def markedGap (s : Tree) (offset q : ℕ) := decide (offset≤q) && has s (q-offset)

theorem marked_eq (s : Tree) (ok : valid s=true) (off i : ℕ) :
    markedGap s off i=(word s <<< off).testBit i := by
  simp only [markedGap,Nat.testBit_shiftLeft,has_eq s ok]

theorem complementary {x lo size i : ℕ} {s : Tree} {off : ℕ} (ok : valid s=true)
    (checked : ((x >>> lo) ^^^ SplitCount.mask size) &&& SplitCount.mask size=word s <<< off)
    (low : lo≤ i) (hi : i < lo+size) (no : markedGap s off (i-lo)=false) : x.testBit i=true := by
  have b := congrArg (fun n : ℕ => n.testBit (i-lo)) checked
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,SplitCount.mask_bit,
    show lo+(i-lo)=i by omega,decide_eq_true (show i-lo<size by omega),Bool.and_true,
    ←marked_eq s ok] at b
  cases xx : x.testBit i <;> simp_all
end PrimeFourthWindows.Gaps

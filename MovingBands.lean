import TopUnion
import MirrorSeed
open private PrimeFourthUniversal.Cross.Top.inject_bit from TopWindow
namespace PrimeFourthCover.Moving
open PrimeFourthUniversal.Cross PrimeFourthUniversal.Cross.Top PrimeFourthChunks PrimeFourthWindows
abbrev Word := ℕ×ℕ
abbrev Row := List Word
abbrev Step := ℕ×List (ℕ×ℕ)
def fetch (xs : Row) (k : ℕ) := xs[k]?.getD (0,0)
def valid (ds : List ℕ) (xs : Row) := ∀ k i, (fetch xs k).2.testBit i=true →
  (whole ds k).testBit ((fetch xs k).1+i)=true

def cell (d : ℕ) (old : Row) (k : ℕ) (span : ℕ×ℕ) : Word :=
  let l:=span.1; let w:=span.2
  let a:=fetch old k; let b:=fetch old (k-1)
  (l, if w=0 then 0 else capWord (unionWord (inject l w a.1 a.2)
    (if k=0 then 0 else inject l w (b.1+d) b.2)) w)

def advance (old : Row) (s : Step) : Row := s.2.mapIdx fun k span => cell s.1 old k span

private theorem emission (d : ℕ) (old : Row) (k l w i : ℕ) (ds : List ℕ) (prior : valid ds old)
    (hit : (cell d old k (l,w)).2.testBit i=true) : (whole (d::ds) k).testBit (l+i)=true := by
  by_cases empty : w=0
  · simp [cell,empty] at hit
  simp only [cell,if_neg empty,cap_bit,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨bits,fit⟩ := hit
  rw [unionWord_eq,Nat.testBit_or,Bool.or_eq_true] at bits
  rcases bits with a|b
  · rw [PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ fit,Bool.and_eq_true,decide_eq_true_eq] at a
    have h := prior k _ a.2
    rw [Nat.add_sub_of_le a.1] at h
    cases k with
    | zero => exact h
    | succ k => simpa only [whole,Nat.testBit_or,h,Bool.true_or] 
  · cases k with
    | zero => simp at b
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
        PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ fit,Bool.and_eq_true,decide_eq_true_eq] at b
      have oldbit := prior k _ b.2
      have offset : (fetch old k).1+(l+i-((fetch old k).1+d))=l+i-d := by omega
      rw [offset] at oldbit
      simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (show d ≤ l+i by omega),Bool.true_and,oldbit,Bool.or_true]

theorem advance_valid {ds : List ℕ} {old : Row} (h : valid ds old) (s : Step) : valid (s.1::ds) (advance old s) := by
  intro k i lit
  by_cases mem : k<s.2.length
  · have at_ : fetch (advance old s) k=cell s.1 old k s.2[k] := by simp [fetch,advance,List.getElem?_eq_getElem,mem]
    rw [at_] at lit ⊢
    exact emission s.1 old k _ _ i ds h lit
  · have off : fetch (advance old s) k=(0,0) := by
      simp [fetch,advance,List.getElem?_eq_none,show s.2.length≤k by omega]
    simp [off] at lit

def start : Row := [(0,1)]
private theorem start_valid : valid [] start := by
  intro k i lit
  cases k with
  | zero => simpa [fetch,start,whole] using lit
  | succ k => simp [fetch,start] at lit

theorem completed (ss : List Step) : valid (ss.map Prod.fst).reverse (ss.foldl advance start) := by
  have go (rs : List Step) (ds : List ℕ) (row : Row) (good : valid ds row) :
      valid ((rs.map Prod.fst).reverse++ds) (rs.foldl advance row) := by
    induction rs generalizing ds row with
    | nil => simpa using good
    | cons s tail ih =>
      simpa [List.reverse_cons,List.append_assoc] using ih (s.1::ds) _ (advance_valid good s)
  simpa using go ss [] start start_valid
end PrimeFourthCover.Moving

import AllResidues
namespace PrimeFourthCover.Grow
open PrimeFourthChunks
abbrev Span := ℕ × ℕ
abbrev Table := List (List Span)
def row (s : Table) (k : ℕ) := s[k]?.getD []
def Valid (ds : List ℕ) (s : Table) := ∀ k b, b∈row s k → ∀ q, b.1≤q → q≤b.2 → (whole ds k).testBit q=true

def filled (q last : ℕ) : List Span → Bool
  | [] => decide (last<q)
  | (a,b)::ss => if a≤q ∧ q≤b then filled (b+1) last ss else filled q last ss

theorem filled_sound (P : ℕ → Prop) (bs : List Span) (known : ∀ b∈bs,∀ q,b.1≤q → q≤b.2 → P q)
    {first last : ℕ} (ok : filled first last bs=true) (q : ℕ) (lo : first≤q) (hi : q≤last) : P q := by
  induction bs generalizing first with
  | nil => have h := of_decide_eq_true ok; omega
  | cons b bs ih =>
    obtain ⟨u,v⟩ := b
    have tail := fun b hb => known b (List.mem_cons_of_mem _ hb)
    by_cases hit : u≤first ∧ first≤v
    · simp only [filled,if_pos hit] at ok
      by_cases inside : q≤v
      · exact known (u,v) List.mem_cons_self q (by exact hit.1.trans lo) inside
      · exact ih tail ok (by omega)
    · simp only [filled,if_neg hit] at ok
      exact ih tail ok lo

def shift (d : ℕ) (b : Span) : Span := (b.1+d,b.2+d)
def place (b : Span) : List Span → List Span
  | [] => [b]
  | a::xs => if b.1≤a.1 then b::a::xs else a::place b xs
def sortBand : List Span → List Span
  | [] => []
  | b::xs => place b (sortBand xs)
private theorem place_mem (a b : Span) (xs : List Span) : a∈place b xs ↔ a=b ∨ a∈xs := by
  induction xs with
  | nil => simp [place]
  | cons c xs ih => simp only [place];split <;> simp_all [or_left_comm]
private theorem sorted_mem (a : Span) (xs : List Span) : a∈sortBand xs ↔ a∈xs := by
  induction xs with
  | nil => simp [sortBand]
  | cons c xs ih => simp [sortBand,place_mem,ih]
def sources (d : ℕ) (s hints : Table) (k : ℕ) : List Span :=
  sortBand (row s k ++ (if k=0 then [] else (row s (k-1)).map (shift d)) ++ row hints k)

theorem source_sound (ds : List ℕ) (d k : ℕ) {s hints : Table} (old : Valid ds s) (extra : Valid (d::ds) hints)
    {b : Span} (mem : b∈sources d s hints k) {q : ℕ} (lo : b.1≤q) (hi : q≤b.2) :
    (whole (d::ds) k).testBit q=true := by
  simp only [sources,sorted_mem,List.mem_append] at mem
  rcases mem with (past|added)|hint
  · have h := old k b past q lo hi
    cases k <;> simp [whole,Nat.testBit_or,h]
  · cases k with
    | zero => simp at added
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,List.mem_map] at added
      obtain ⟨a,inOld,rfl⟩ := added
      simp only [shift] at lo hi
      have before := old k a inOld (q-d) (by omega) (by omega)
      simp [whole,Nat.testBit_or,Nat.testBit_shiftLeft,before,show d≤q by omega]
  · exact extra k b hint q lo hi

def check (d : ℕ) (s hints next : Table) : Bool :=
  (List.range next.length).all fun k => (row next k).all fun b => filled b.1 b.2 (sources d s hints k)

theorem next_valid (ds : List ℕ) (d : ℕ) {s hints next : Table} (old : Valid ds s) (extra : Valid (d::ds) hints)
    (ok : check d s hints next=true) : Valid (d::ds) next := by
  intro k b mem q lo hi
  have inbounds : k<next.length := by
    by_contra! outside
    simp [row,List.getElem?_eq_none outside] at mem
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok k (List.mem_range.mpr inbounds)) b mem
  apply filled_sound (fun i => (whole (d::ds) k).testBit i=true) _ _ test q lo hi
  intro z hz i l h
  exact source_sound ds d k old extra hz l h

theorem empty_valid (ds : List ℕ) : Valid ds [] := by simp [Valid,row]

theorem finish (s : Table) (done_ : Valid PrimeFourthBand.weights s) (k a b : ℕ)
    (mem : (a,b)∈row s k) (q : ℕ) (lo : a≤q) (hi : q≤b) (bound : q≤340250525752/240) : Reach k q := by
  apply (PrimeFourthRows.row_spec _ _ (Finset.sort_nodup _ _) _ _ bound).mp
  change (PrimeFourthRows.rows (340250525752/240) PrimeFourthRows.primes k).testBit q=true
  rw [PrimeFourthBand.row_reverse _ _ _ bound,PrimeFourthBand.rows_whole _ _ _ _ bound]
  exact done_ k (a,b) mem q lo hi

end PrimeFourthCover.Grow

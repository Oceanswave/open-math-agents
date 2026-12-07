import CoarseSupport
open private PrimeFourthUniversal.Cross.Net.source from WindowNetwork
open private PrimeFourthUniversal.Cross.Net.Code.slide_eq from EncodedMoves
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows Code

abbrev Meta := ℕ×Box
abbrev Item := Meta×ℕ
abbrev Note := Meta×ℕ×ℕ
def absent : Item := ((0,(0,0)),0)
def metaBox (M : ℕ) (s : Layer) (x : ℕ) : Box := projection M (x%M) (select s (x/M))
def Reliable (K M : ℕ) (ds : List ℕ) (v : Item) :=
  ∀ q,pull v.1.2 v.2 q=(test v.1.2 q && model K M ds v.1.1 q)
def Good (K M : ℕ) (ds : List ℕ) (st : List Item) := ∀ v∈st,Reliable K M ds v
def pick (st : List Item) (i : ℕ) : Item := ((absent::st).toArray[i]?).getD absent

theorem fallback (K M : ℕ) (ds : List ℕ) : Reliable K M ds absent := by
  intro q;simp [absent,pull,test]
theorem selected {K M : ℕ} {ds : List ℕ} {st : List Item} (h : Good K M ds st) (i : ℕ) :
    Reliable K M ds (pick st i) := by
  unfold pick
  rw [List.getElem?_toArray]
  cases eq : (absent::st)[i]? with
  | none=>exact fallback K M ds
  | some a=>
    have member:=List.mem_of_getElem? eq
    rcases List.mem_cons.mp member with rfl|mem
    · exact fallback K M ds
    · exact h _ mem

def permitted (d : ℕ) (span box target : Box) :=
  inside (meet (translated d span) target) (translated d box)

private theorem subset_self (s : Box) : inside s s=true := by simp [inside]

theorem correct_input {K M : ℕ} {ds : List ℕ} {s : Layer} (mp : 0 < M) (bound : Bounds K ds s)
    {x d : ℕ} {v : Item} (rel : Reliable K M ds v) (id : v.1.2.2=0 ∨ v.1.1=x)
    (empty : v.1.2.2=0 → v.2=0)
    {dst : Box} (pass : permitted d (metaBox M s x) v.1.2 dst=true)
    {q : ℕ} (inside_ : Mem dst q) :
    (read dst v.1.2 d v.2).testBit (q-dst.1) =
      (decide (d≤q) && model K M ds x (q-d)) := by
  apply PrimeFourthUniversal.Cross.Net.source (a:=metaBox M s x) (b:=translated d (metaBox M s x)) _ _ inside_
  · intro i
    constructor
    · intro hit
      by_cases good : x<(K+1)*M
      · have j : x/M≤K := by
          have h:=(Nat.div_lt_iff_lt_mul mp).mpr good
          omega
        apply project_bound mp (Nat.mod_lt _ mp)
        exact bound _ j _ (by simpa [model,good] using hit)
      · simp [model,good] at hit
    · rcases id with zero|fixed
      · simp [pull,test,zero,empty zero]
      · rw [←fixed];exact rel i
  · exact Bool.and_eq_true_iff.mpr ⟨subset_self _,pass⟩

def labelOK (v : Meta) (x : ℕ) := decide (v.2.2=0 ∨ v.1=x)
def edge (K M d x : ℕ) : Edge :=
  (x,if x/M=0 then (K+1)*M else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
theorem at_edge {K M d x : ℕ} (valid : x<(K+1)*M) : (circuit K M d)[x]?=some (edge K M d x) := by
  simp [circuit,edge,List.getElem?_range,valid]
end PrimeFourthUniversal.Cross.Net.Local


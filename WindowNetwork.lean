import MovingExact
open private PrimeFourthUniversal.Cross.Top.inject_bit from TopWindow
open private PrimeFourthCover.Moving.link_sound from MovingExact
namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthWindows PrimeFourthCover.Moving
abbrev Box := ℕ×ℕ
abbrev Layer := List Box
abbrev Edge := ℕ×ℕ×ℕ
abbrev Circuit := List Edge
def select (v : Layer) (j : ℕ) : Box := v[j]?.getD (0,0)
def val (xs : List ℕ) (j : ℕ) := xs[j]?.getD 0
def test (b : Box) (q : ℕ) := decide (b.1≤q ∧ q<b.1+b.2)
def pull (b : Box) (x q : ℕ) := decide (b.1≤q) && x.testBit (q-b.1)
def Enc (state : List ℕ) (raw : ℕ→ℕ→Bool) (space win : Layer) :=
  ∀ j q,(raw j q=true → Mem (select space j) q) ∧
    pull (select win j) (val state j) q=(test (select win j) q && raw j q)
def gate (parent : ℕ→ℕ→Bool) (e : Edge) (q : ℕ) :=
  parent e.1 q || (decide (e.2.2≤q) && parent e.2.1 (q-e.2.2))
def rawNext (cs : Circuit) (parent : ℕ→ℕ→Bool) (j q : ℕ) :=
  (cs[j]?.map (fun e=>gate parent e q)).getD false
def read (target old : Box) (d x : ℕ) := Top.inject target.1 target.2 (old.1+d) x
def combine (e : Edge) (w : Box) (old : Layer) (xs : List ℕ) :=
  if w.2=0 then 0 else capWord (unionWord (read w (select old e.1) 0 (val xs e.1))
     (read w (select old e.2.1) e.2.2 (val xs e.2.1))) w.2
def next (cs : Circuit) (win old : Layer) (xs : List ℕ) :=
  cs.mapIdx fun j e => combine e (select win j) old xs
def check (cs : Circuit) (before old after win : Layer) :=
  (cs.zipIdx).all fun (e,j) =>
    link 0 (select before e.1) (select old e.1) (select after j) (select win j) &&
    link e.2.2 (select before e.2.1) (select old e.2.1) (select after j) (select win j)

private theorem source {a b w v : Box} {d q x : ℕ} {f : ℕ→Bool}
    (agree : ∀ i,(f i=true → Mem a i) ∧ pull w x i=(test w i && f i))
    (valid : link d a w b v=true) (inside : Mem v q) :
    (read v w d x).testBit (q-v.1)=(decide (d≤q) && f (q-d)) := by
  have bounds : v.1≤q ∧ q<v.1+v.2 := inside
  rw [read,PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ (by omega),Nat.add_sub_of_le bounds.1]
  by_cases available : d≤q
  · have id : q-d+d=q := Nat.sub_add_cancel available
    have eq : (decide (w.1+d≤q) && x.testBit (q-(w.1+d)))=pull w x (q-d) := by
      simp only [pull,show w.1≤q-d ↔ w.1+d≤q by omega,show q-(w.1+d)=q-d-w.1 by omega]
    rw [eq,(agree _).2,decide_eq_true available,Bool.true_and]
    cases h : f (q-d)
    · simp
    · have hit:=((PrimeFourthCover.Moving.link_sound valid ((agree _).1 h)).2 (by rw [id];exact inside))
      simp [test,show w.1≤q-d ∧ q-d<w.1+w.2 from hit]
  · simp [available,show ¬w.1+d≤q by omega]

theorem advance {cs : Circuit} {before old after win : Layer} {state : List ℕ} {raw : ℕ→ℕ→Bool}
    (h : Enc state raw before old) (pass : check cs before old after win=true) :
    Enc (next cs win old state) (rawNext cs raw) after win := by
  intro j q
  by_cases present : j<cs.length
  · let e:=cs[j]
    have rule := List.all_eq_true.mp pass (e,j) (by simp [e,List.mem_zipIdx_iff_getElem? ,present])
    obtain ⟨skip,take⟩:=Bool.and_eq_true_iff.mp rule
    have out : rawNext cs raw j q=gate raw e q := by simp [rawNext,e,List.getElem?_eq_getElem present]
    have outVal : val (next cs win old state) j=combine e (select win j) old state := by simp [val,next,e,present]
    rw [out,outVal]
    let v:=select win j
    constructor
    · intro lit
      rcases Bool.or_eq_true_iff.mp lit with a|b
      · exact (by simpa using (PrimeFourthCover.Moving.link_sound skip ((h _ _).1 a)).1)
      · obtain ⟨d,z⟩:=Bool.and_eq_true_iff.mp b
        have cover:=(PrimeFourthCover.Moving.link_sound take ((h _ _).1 z)).1
        simpa only [Nat.sub_add_cancel (of_decide_eq_true d)] using cover
    · by_cases inside : Mem v q
      · have bounds : v.1≤q ∧ q<v.1+v.2 := inside
        change pull v (combine e v old state) q=(test v q && gate raw e q)
        simp only [pull,test,decide_eq_true bounds,decide_eq_true bounds.1,Bool.true_and,
          combine,if_neg (show v.2≠0 by omega),cap_bit,decide_eq_true (show q-v.1<v.2 by omega),Bool.and_true,
          unionWord_eq,Nat.testBit_or,gate]
        rw [source (h e.1) skip inside,source (h e.2.1) take inside]
        simp
      · have no : ¬(v.1≤q ∧ q<v.1+v.2) := inside
        change pull v (combine e v old state) q=(test v q && _)
        by_cases start : v.1≤q
        · by_cases zero : v.2=0
          · simp [combine,zero,pull,test,no]
          · simp [combine,zero,pull,test,no,cap_bit,show ¬q-v.1<v.2 by omega]
        · simp [pull,test,start]
  · have off : rawNext cs raw j q=false := by simp [rawNext,List.getElem?_eq_none (by omega : cs.length≤j)]
    have z : val (next cs win old state) j=0 := by simp [val,next,show cs.length≤j by omega]
    simp [off,z,pull]
end PrimeFourthUniversal.Cross.Net

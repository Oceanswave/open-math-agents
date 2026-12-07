import MovingWindows
open private PrimeFourthUniversal.Cross.Top.inject_bit from TopWindow
namespace PrimeFourthCover.Moving
open PrimeFourthRows PrimeFourthBand PrimeFourthChunks PrimeFourthUniversal.Cross PrimeFourthUniversal.Cross.Top PrimeFourthWindows

def Mem (v : Word) (q : ℕ) := v.1 ≤ q ∧ q < v.1+v.2
def inside (a b : Word) := decide (a.2=0 ∨ (b.1≤a.1 ∧ a.1+a.2≤b.1+b.2))
def meet (a b : Word) : Word := (max a.1 b.1,min (a.1+a.2) (b.1+b.2)-max a.1 b.1)
def translated (d : ℕ) (a : Word) : Word := (a.1+d,a.2)
def link (d : ℕ) (oldSpace oldWin newSpace newWin : Word) :=
  inside (translated d oldSpace) newSpace &&
  inside (meet (translated d oldSpace) newWin) (translated d oldWin)

private theorem inside_sound {a b : Word} (h : inside a b=true) {q : ℕ} (v : Mem a q) : Mem b q := by
  have test := of_decide_eq_true h
  unfold Mem at *
  omega
private theorem link_sound {d q : ℕ} {a w b v : Word} (h : link d a w b v=true)
    (src : Mem a q) : Mem b (q+d) ∧ (Mem v (q+d) → Mem w q) := by
  obtain ⟨whole,win⟩ := Bool.and_eq_true_iff.mp h
  have in_ : Mem (translated d a) (q+d) := by simp only [Mem,translated] at *;omega
  refine ⟨inside_sound whole in_,fun dst => ?_⟩
  have middle : Mem (meet (translated d a) v) (q+d) := by simp only [Mem,meet,translated] at *;omega
  have pre := inside_sound win middle
  simp only [Mem,translated] at *;omega

def Good (K : ℕ) (ds : List ℕ) (xs spans space : Row) := ∀ k≤K,∀ q, (whole ds k).testBit q=true →
  Mem (fetch space k) q ∧ (Mem (fetch spans k) q →
    (fetch xs k).1=(fetch spans k).1 ∧ (fetch xs k).2.testBit (q-(fetch spans k).1)=true)

def audit (K : ℕ) (s : Step) (oldWin oldSpace space : Row) := (List.range (K+1)).all fun k =>
  link 0 (fetch oldSpace k) (fetch oldWin k) (fetch space k) (fetch s.2 k) &&
  (if k=0 then true else link s.1 (fetch oldSpace (k-1)) (fetch oldWin (k-1)) (fetch space k) (fetch s.2 k))

private theorem at_cell {old : Row} {s : Step} {k q : ℕ} (within : Mem (fetch s.2 k) q) :
    fetch (advance old s) k=cell s.1 old k (fetch s.2 k) := by
  have mem : k<s.2.length := by
    by_contra! no
    simp [fetch,List.getElem?_eq_none no,Mem] at within
  simp [fetch,advance,mem]

private theorem source_bit {l w d base x q : ℕ} (within : Mem (l,w) (q+d)) (mem : base ≤ q) (hit : x.testBit (q-base)=true) :
    (inject l w (base+d) x).testBit (q+d-l)=true := by
  simp only [Mem] at within
  rw [PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ (by omega),decide_eq_true (by omega : base+d≤l+(q+d-l)),Bool.true_and]
  rwa [show l+(q+d-l)-(base+d)=q-base by omega]

private theorem preserve {K : ℕ} {ds : List ℕ} {old oldWin oldSpace space : Row} (s : Step)
    (prev : Good K ds old oldWin oldSpace) (pass : audit K s oldWin oldSpace space=true) :
    Good K (s.1::ds) (advance old s) s.2 space := by
  intro k hk q hit
  obtain ⟨skip,take⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass k (List.mem_range.mpr (by omega)))
  let v:=fetch s.2 k
  have retained (in_ : Mem v q) (use : (unionWord
      (inject v.1 v.2 (fetch old k).1 (fetch old k).2)
      (if k=0 then 0 else inject v.1 v.2 ((fetch old (k-1)).1+s.1) (fetch old (k-1)).2)).testBit (q-v.1)=true) :
      (fetch (advance old s) k).1=v.1 ∧ (fetch (advance old s) k).2.testBit (q-v.1)=true := by
    rw [at_cell in_]
    change v.1=v.1 ∧ (if v.2=0 then 0 else capWord _ v.2).testBit (q-v.1)=true
    have b : v.1≤q ∧ q<v.1+v.2 := in_
    constructor
    · rfl
    · rw [if_neg (show v.2≠0 by omega),cap_bit,decide_eq_true (show q-v.1<v.2 by omega),Bool.and_true]
      exact use
  have stay (prevhit : (whole ds k).testBit q=true) : Mem (fetch space k) q ∧
      (Mem v q → (fetch (advance old s) k).1=v.1 ∧ (fetch (advance old s) k).2.testBit (q-v.1)=true) := by
    obtain ⟨box,pr⟩:=prev k hk q prevhit
    obtain ⟨bd,can⟩:=link_sound skip box
    refine ⟨bd,fun inside_ => ?_⟩
    obtain ⟨base,lit⟩ := pr (can inside_)
    apply retained inside_
    rw [unionWord_eq,Nat.testBit_or,Bool.or_eq_true]
    apply Or.inl
    have starts := (can inside_).1
    rw [base] at *
    simpa only [Nat.add_zero] using source_bit (d:=0) (l:=v.1) (w:=v.2) inside_ starts lit
  cases k with
  | zero => exact stay hit
  | succ k =>
    change ((whole ds (k+1)) ||| (whole ds k <<< s.1)).testBit q=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
    rcases hit with oldhit|⟨room,fired⟩
    · exact stay oldhit
    · simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one] at take
      obtain ⟨box,pr⟩:=prev k (by omega) _ fired
      obtain ⟨bd,can⟩:=link_sound take box
      have same : q-s.1+s.1=q := Nat.sub_add_cancel room
      rw [same] at bd can
      refine ⟨bd,fun inside_ => ?_⟩
      obtain ⟨base,lit⟩ := pr (can inside_)
      apply retained inside_
      rw [unionWord_eq,Nat.testBit_or,Bool.or_eq_true]
      apply Or.inr
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      have bit := source_bit (d:=s.1) (l:=v.1) (w:=v.2) (by simpa only [same] using inside_) (can inside_).1 lit
      simpa only [same,base] using bit
end PrimeFourthCover.Moving

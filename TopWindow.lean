import SlicedPopulation
namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthWide PrimeFourthBand

def inject (off w d x : ℕ) :=
  if off ≤ d then move w (d-off) x else capWord (x >>> (off-d)) w

private theorem inject_bit (off w d x i : ℕ) (lo : i < w) :
    (inject off w d x).testBit i=(decide (d ≤ off+i) && x.testBit (off+i-d)) := by
  by_cases up : off ≤ d
  · rw [inject,if_pos up,move_bit _ _ _ _ lo,show i-(d-off)=off+i-d by omega]
    simp only [show d-off ≤ i ↔ d ≤ off+i by omega]
  · simp [inject,up,cap_bit,lo,Nat.testBit_shiftRight,show d ≤ off+i by omega,show off-d+i=off+i-d by omega]

private theorem value_all (c d a b i : ℕ) :
    (value c d a b).testBit i=(decide (i < c) && (a.testBit i || (decide (d ≤ i) && b.testBit (i-d)))) := by
  by_cases lo : i < c
  · simp [lo,value_bit c d a b i lo]
  · by_cases z : c=0
    · simp [value,z,lo]
    · by_cases dead : c ≤ d
      · simp [value,z,dead,trim_bit,lo]
      · simp [value,z,dead,trim_bit,Nat.testBit_shiftLeft,Nat.testBit_or,lo,show ¬i-d < c-d by omega]

def step (k off W : ℕ) (state : List ℕ × ℕ) (cs : Shape) : List ℕ × ℕ :=
  let spec := slot cs k
  let w := min W (spec.1-off)
  let p := if w=0 then 0 else unionWord (capWord state.2 w)
    (inject off w spec.2 (field state.1 (k-1)))
  (cellsWord cs state.1 0,p)

def Agrees (k off W : ℕ) (state : List ℕ × ℕ) : Prop :=
  ∀ i, state.2.testBit i=(decide (i < W) && (field state.1 k).testBit (off+i))

private theorem step_valid {k off W : ℕ} (kp : 0 < k) (st : List ℕ × ℕ) (cs : Shape)
    (prior : Agrees k off W st) : Agrees k off W (step k off W st cs) := by
  intro i
  by_cases present : k < cs.length
  · let c := cs[k].1; let d := cs[k].2
    have spec : slot cs k=(c,d) := by simp [slot,List.getElem?_eq_getElem present,c,d]
    dsimp only [step]
    rw [spec,cellsWord_eq,cell_index _ _ _ _ present,if_neg (by omega : k≠0),value_all]
    simp only [show cs[k].1=c from rfl,show cs[k].2=d from rfl]
    by_cases win : i < min W (c-off)
    · have fit : i < W := by omega
      have ci : off+i < c := by omega
      have nz : min W (c-off)≠0 := by omega
      simp only [if_neg nz,unionWord_eq,Nat.testBit_or,cap_bit,decide_eq_true win,Bool.and_true,
        inject_bit _ _ _ _ _ win,prior i,decide_eq_true fit,decide_eq_true ci,Bool.true_and]
    · have clear : (decide (i < W) && (decide (off+i < c)))=false := by
        by_cases a : i < W <;> simp [a,show i < W → ¬off+i < c by omega]
      have inj : (inject off (min W (c-off)) d (field st.1 (k-1))).testBit i=false := by
        by_cases up : off ≤ d
        · unfold inject move;rw [if_pos up];split
          next small => rw [Nat.testBit_shiftLeft,cap_bit];simp [show ¬i-(d-off) < min W (c-off)-(d-off) by omega]
          next => simp
        · simp [inject,up,cap_bit,win]
      simp only [←Bool.and_assoc,clear,Bool.false_and]
      split
      next => simp
      next => simp [unionWord_eq,Nat.testBit_or,cap_bit,win,inj]
  · have spec : slot cs k=(0,0) := by simp [slot,List.getElem?_eq_none (by omega : cs.length ≤ k)]
    have e : field (cellsWord cs st.1 0) k=0 := by
      rw [cellsWord_eq,field,List.getElem?_eq_none (by rw [size_cells];omega)];rfl
    simp [step,spec,e]

def read (k off W : ℕ) (shapes : List Shape) :=
  (shapes.foldl (step k off W) ([1],0)).2

theorem read_bit (k off W : ℕ) (shapes : List Shape) (kp : 0 < k) (i : ℕ) :
    (read k off W shapes).testBit i=(decide (i < W) && (field (fastRow shapes) k).testBit (off+i)) := by
  have general (ls : List Shape) (st : List ℕ × ℕ) (ok : Agrees k off W st) :
      Agrees k off W (ls.foldl (step k off W) st) ∧
      (ls.foldl (step k off W) st).1=ls.foldl (fun xs cs => cellsWord cs xs 0) st.1 := by
    induction ls generalizing st with
    | nil => exact ⟨ok,rfl⟩
    | cons cs ls ih => exact ih _ (step_valid kp st cs ok)
  have initial : Agrees k off W ([1],0) := by
    intro t;have z : field [1] k=0 := by cases k with | zero => omega | succ k => simp [field]
    simp [z]
  obtain ⟨correct,rows⟩ := general shapes _ initial
  exact (correct i).trans (by rw [rows];rfl)
end PrimeFourthUniversal.Cross.Top


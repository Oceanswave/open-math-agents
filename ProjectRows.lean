import TopUnion
open private PrimeFourthUniversal.Cross.Top.value_all from TopWindow
namespace PrimeFourthUniversal.Cross.Project
open PrimeFourthWindows
abbrev Row := List (List ℕ)
def get (a : Row) (j r : ℕ) := field (a[j]?.getD []) r
def width (M c r : ℕ) := (c+(M-1)-r)/M
def previous (M d r : ℕ) := (r+M-d%M)%M
def shift (M d r : ℕ) := (d+previous M d r)/M
def cell (M c d : ℕ) (a b : List ℕ) (r : ℕ) :=
  cellWord (width M c r) (shift M d r) (field a r) (field b (previous M d r))
def advance (M : ℕ) : Shape → Row → List ℕ → Row
  | [],_,_ => []
  | (c,d)::ss,old,b => ((List.range M).map (cell M c d (old.headD []) b)) :: advance M ss old.tail (old.headD [])
def run (M : ℕ) (ss : List Shape) := ss.foldl (fun old cs => advance M cs old []) [[1]]
def exactRow (M : ℕ) (a : Row) (v : List ℕ) := ∀ j r, r < M → ∀ i,(get a j r).testBit i=(field v j).testBit (M*i+r)

private theorem split {M d r : ℕ} (pos : 0<M) (rlt : r<M) :
    previous M d r<M ∧ d+previous M d r=M*shift M d r+r := by
  have h:=Nat.mod_lt d pos
  have id:=Nat.mod_add_div d M
  by_cases le : d%M≤r
  · have pre : previous M d r=r-d%M := by
      unfold previous
      rw [show r+M-d%M=(r-d%M)+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have sum : d+previous M d r=r+M*(d/M) := by omega
    have sh : shift M d r=d/M := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩
  · have pre : previous M d r=r+M-d%M := Nat.mod_eq_of_lt (by omega)
    have sum : d+previous M d r=r+M*(d/M+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    have sh : shift M d r=d/M+1 := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩

theorem width_iff {M c r i : ℕ} (pos : 0<M) (rlt : r<M) : i < width M c r ↔ M*i+r<c := by
  change i < (c+(M-1)-r)/M ↔ _
  rw [show i < (c+(M-1)-r)/M ↔ i+1 ≤ (c+(M-1)-r)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
  omega

private theorem cell_ok {M c d r i : ℕ} {a b : List ℕ} {x y : ℕ} (mp : 0<M) (rp : r<M)
    (left : ∀ z, (field a r).testBit z=x.testBit (M*z+r))
    (right : ∀ z, (field b (previous M d r)).testBit z=y.testBit (M*z+previous M d r)) :
    (cell M c d a b r).testBit i=(value c d x y).testBit (M*i+r) := by
  obtain ⟨lt_,eq⟩:=split (d:=d) mp rp
  rw [cell,cellWord_eq,PrimeFourthUniversal.Cross.Top.value_all,PrimeFourthUniversal.Cross.Top.value_all,left]
  simp only [width_iff mp rp]
  by_cases fits : shift M d r ≤ i
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
    have mul : M*i=M*shift M d r+M*z := by rw [hz,Nat.mul_add]
    simp only [decide_eq_true fits,decide_eq_true (show d≤M*i+r by omega),Bool.true_and,right]
    rw [show i-shift M d r=z by omega,show M*z+previous M d r=M*i+r-d by omega]
  · have lower : i+1 ≤ shift M d r := by omega
    have mul:=Nat.mul_le_mul_left M lower
    rw [Nat.mul_add,Nat.mul_one] at mul
    simp [fits,show ¬d≤M*i+r by omega]

private theorem advance_ok {M : ℕ} (pos : 0<M) (ss : Shape) (old : Row) (xs b : List ℕ) (y : ℕ)
    (prior : exactRow M old xs)
    (lower : ∀ r<M,∀ i,(field b r).testBit i=y.testBit (M*i+r)) :
    exactRow M (advance M ss old b) (applyCells ss xs y) := by
  induction ss generalizing old xs b y with
  | nil => intro j r hr i;simp [advance,applyCells,get,field]
  | cons h ss ih =>
    obtain ⟨c,d⟩:=h
    have head (z : ℕ) (hz : z<M) (i : ℕ) : (field (old.headD []) z).testBit i=(xs.headD 0).testBit (M*i+z) := by
      simpa [get,field,List.headD_eq_head?_getD,List.head?_eq_getElem?] using prior 0 z hz i
    intro j r hr i
    cases j with
    | zero =>
      simp only [advance,applyCells,get,List.getElem?_cons_zero,Option.getD_some,field,List.getElem?_map,List.getElem?_range,hr,decide_true] 
      simpa [field,hr,List.getElem?_range] using cell_ok (c:=c) (d:=d) pos hr (head r hr) (lower _ (split (d:=d) pos hr).1)
    | succ j =>
      have tail : exactRow M old.tail xs.tail := by
        intro k z hz i
        simpa [get,field,List.getElem?_tail] using prior (k+1) z hz i
      exact ih _ _ _ _ tail head j r hr i

theorem run_ok {M : ℕ} (pos : 0<M) (ss : List Shape) : exactRow M (run M ss) (fastRow ss) := by
  have go (ls : List Shape) (old : Row) (xs : List ℕ) (h : exactRow M old xs) :
      exactRow M (ls.foldl (fun old cs => advance M cs old []) old) (ls.foldl (fun v s => cellsWord s v 0) xs) := by
    induction ls generalizing old xs with
    | nil => exact h
    | cons cs ls ih =>
      apply ih
      change exactRow M (advance M cs old []) (cellsWord cs xs 0)
      rw [cellsWord_eq]
      exact advance_ok pos cs _ _ _ _ h (by simp [field])
  apply go
  intro j r hr i
  cases j with
  | succ j => simp [get,field]
  | zero =>
    cases r with
    | zero =>
      apply Bool.eq_iff_iff.mpr
      simp [get,field,Nat.testBit_one_eq_true_iff_self_eq_zero,Nat.ne_of_gt pos]
    | succ r =>
      apply Bool.eq_iff_iff.mpr
      simp [get,field,Nat.testBit_one_eq_true_iff_self_eq_zero]
end PrimeFourthUniversal.Cross.Project

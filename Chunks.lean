import Mathlib
namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


def readRow (old : List (List ℕ)) (k j : ℕ) : ℕ := ((old[k]?.getD [])[j]?).getD 0

def memo (w n K : ℕ) (ds : List ℕ) : List (List ℕ) :=
  ds.foldr (fun d old => List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j =>
    readRow old k j ||| (if k.val=0 then 0 else shiftInto w d j (readRow old (k.val-1))))
    (List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j => if k.val=0 ∧ j.val=0 then 1 else 0)

private theorem lookup {C : Type*} (z : C) {n k : ℕ} (f : Fin n → C) (hk : k<n) :
    (List.ofFn f)[k]?.getD z=f ⟨k,hk⟩ := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hk)]
  simp only [List.getElem_ofFn,Option.getD_some]

private theorem read_grid {n K k j : ℕ} (f : Fin K → Fin n → ℕ) (hk : k<K) (hj : j<n) :
    readRow (List.ofFn fun i => List.ofFn (f i)) k j=f ⟨k,hk⟩ ⟨j,hj⟩ := by
  rw [readRow,lookup _ _ hk,lookup _ _ hj]

private theorem at_start (w k j : ℕ) (hw : 0<w) :
    segment w (if k=0 then 1 else 0) j = (if k=0 ∧ j=0 then 1 else 0) := by
  by_cases hk : k=0
  · by_cases hj : j=0
    · simp [segment,hk,hj,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')]
    · have cut : 1<2^(j*w) := Nat.one_lt_two_pow (Nat.mul_ne_zero hj hw.ne')
      simp [segment,hk,hj,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt cut]
  · simp [segment,hk]

theorem memo_exact (w n K : ℕ) (ds : List ℕ) (hw : 0<w) {k j : ℕ} (hk : k≤K) (hj : j<n) :
    readRow (memo w n K ds) k j=chunk w ds k j := by
  induction ds generalizing k j with
  | nil =>
    simp only [memo,List.foldr_nil]
    rw [read_grid _ (by omega) hj,chunk,at_start w k j hw]
  | cons d ds ih =>
    change readRow (List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j =>
      readRow (memo w n K ds) k j ||| (if k.val=0 then 0 else shiftInto w d j (readRow (memo w n K ds) (k.val-1)))) k j=_
    rw [read_grid _ (by omega) hj,ih hk hj]
    cases k with
    | zero => simp [chunk]
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,chunk]
      have same : ∀ t<n, readRow (memo w n K ds) k t=chunk w ds k t :=
        fun t ht => ih (by omega) ht
      unfold shiftInto
      have h1 : j-d/w<n := lt_of_le_of_lt (Nat.sub_le _ _) hj
      have h2 : j-d/w-1<n := lt_of_le_of_lt (Nat.sub_le _ _) h1
      rw [same _ h1,same _ h2]

end PrimeFourthChunks

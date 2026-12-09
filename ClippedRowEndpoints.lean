import RationalRowSweep
import TangentContactBlocks
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

private theorem pointQ_le {h j k:ℕ} (le:j≤k) (fit:k≤2^h):pointQ h j≤pointQ h k:=by
  have hreal:=point_order le fit
  unfold pointQ
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact hreal

def edgeTest (up:Bool) (h:ℕ) (x:ℚ):Bool:=
  let d:=x*2^h
  if up then decide (0<x ∧ x<pointQ h (⌈d⌉₊-1))
  else decide ((⌊d⌋₊+1)≤2^h ∧ pointQ h (⌊d⌋₊+1)<x)

theorem edge_correct (up:Bool) (h:ℕ) (x:ℚ) (hx:x∈Icc (0:ℚ) 1):
    edgeTest up h x=true ↔ ∃j:ℕ,j≤2^h ∧ outQ up h j<coordQ up x ∧ coordQ up x < inQ up h j:=by
  let M:ℚ:=2^h
  let d:=x*M
  have P:0<M:=by dsimp [M];positivity
  have D:0≤d:=mul_nonneg hx.1 P.le
  have top:d≤((2^h:ℕ):ℚ):=by push_cast; exact (mul_le_of_le_one_left P.le hx.2)
  have L:⌈d⌉₊≤2^h:=Nat.ceil_le.mpr top
  have right (j:ℕ):x<(j:ℚ)/M ↔ ⌊d⌋₊<j:=(lt_div_iff₀ P).trans (Nat.floor_lt D).symm
  have left (j:ℕ):(j:ℚ)/M<x ↔ j < ⌈d⌉₊:=(div_lt_iff₀ P).trans Nat.lt_ceil.symm
  cases up
  · simp only [edgeTest,outQ,inQ,coordQ,Bool.false_eq_true,if_false,decide_eq_true_eq,neg_lt_neg_iff]
    change (⌊d⌋₊+1≤2^h ∧ pointQ h (⌊d⌋₊+1)<x) ↔ ∃j:ℕ,j≤2^h ∧ x<(j:ℚ)/M ∧ pointQ h j<x
    simp only [right]
    constructor
    · rintro ⟨fit,sign⟩;exact ⟨_,fit,by omega,sign⟩
    · rintro ⟨j,fit,gt,sign⟩
      exact ⟨by omega,(pointQ_le (show ⌊d⌋₊+1≤j by omega) fit).trans_lt sign⟩
  · simp only [edgeTest,outQ,inQ,coordQ,if_true,decide_eq_true_eq]
    change (0<x ∧ x<pointQ h (⌈d⌉₊-1)) ↔ ∃j:ℕ,j≤2^h ∧ (j:ℚ)/M<x ∧ x<pointQ h j
    simp only [left]
    constructor
    · rintro ⟨xp,sg⟩
      have c:0<⌈d⌉₊:=Nat.ceil_pos.mpr (mul_pos xp P)
      exact ⟨_,by omega,by omega,sg⟩
    · rintro ⟨j,jfit,jl,sg⟩
      have dp:0<d:=Nat.ceil_pos.mp (by omega)
      exact ⟨(mul_pos_iff_of_pos_right P).mp dp,sg.trans_le (pointQ_le (show j ≤ ⌈d⌉₊-1 by omega) (by omega))⟩

def indices (h:ℕ) (a b:ℚ):List ℕ:=
  let l:=⌈a*2^h⌉₊;let u:=⌊b*2^h⌋₊;List.range' l (u+1-l)

theorem mem_indices {h m:ℕ} {a b:ℚ} (bp:0≤b) (bu:b≤1):
    m∈indices h a b ↔ m≤2^h ∧ a≤(m:ℚ)/2^h ∧ (m:ℚ)/2^h≤b:=by
  have P:0<(2:ℚ)^h:=by positivity
  have D:0≤b*2^h:=mul_nonneg bp P.le
  have U:⌊b*2^h⌋₊≤2^h:=Nat.floor_le_of_le (by push_cast;exact mul_le_of_le_one_left P.le bu)
  rw [indices,List.mem_range'_1,le_div_iff₀ P,div_le_iff₀ P,←Nat.ceil_le,←Nat.le_floor_iff D]
  omega

def fastSweep (up:Bool) (h:ℕ) (x y:ℚ):Bool:=
  let a:=if up then y else x;let b:=if up then x else y
  decide (b<a) || (edgeTest up h x && (indices h a b).all (neighborQ up h))

theorem fast_sweep_eq (up:Bool) (h:ℕ) (x y:ℚ) (X:x∈Icc (0:ℚ) 1) (Y:y∈Icc (0:ℚ) 1):
    fastSweep up h x y=sweep up h x y:=by
  apply Bool.eq_iff_iff.mpr
  simp only [fastSweep,sweep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.not_eq_true',decide_eq_false_iff_not,←imp_iff_not_or,edge_correct up h x X]
  cases up <;> simp only [Bool.false_eq_true,if_false,if_true,coordQ,outQ,neg_le_neg_iff,neg_lt_neg_iff,
    mem_indices X.1 X.2,mem_indices Y.1 Y.2]
  all_goals grind
#print axioms edge_correct
#print axioms mem_indices
#print axioms fast_sweep_eq
end MinkowskiSeparation.LevelTest

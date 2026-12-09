import SplitFrontierTest
import SweepCodeSoundness
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def overlapIndices (h:ℕ) (a b:ℚ):List ℕ:=
  let p:=⌈a*2^h⌉₊-1
  List.range' p (min (2^h) (⌊b*2^h⌋₊+1)-p)

theorem overlap_index {h j:ℕ} (fit:j<2^h) {a b:ℚ} (hit:intersectsQ (mesh h j) a b=true):
    j∈overlapIndices h a b:=by
  let M:ℕ:=2^h
  have pos:0<(M:ℚ):=by dsimp [M];positivity
  change decide (max a (max ((j:ℚ)/M) _) ≤ min b (min (((j:ℚ)+1)/M) _))=true at hit
  rw [decide_eq_true_eq] at hit
  have left:a≤((j:ℚ)+1)/M:=(le_max_left ..).trans (hit.trans ((min_le_right ..).trans (min_le_left ..)))
  have right:(j:ℚ)/M≤b:=((le_max_left ..).trans (le_max_right ..)).trans (hit.trans (min_le_left ..))
  have ca:⌈a*M⌉₊≤j+1:=Nat.ceil_le.mpr (by simpa using (le_div_iff₀ pos).mp left)
  have fl:j≤⌊b*M⌋₊:=Nat.le_floor ((div_le_iff₀ pos).mp right)
  simp only [overlapIndices,List.mem_range'_1]
  change ⌈a*(2:ℚ)^h⌉₊-1≤j ∧ j<⌈a*(2:ℚ)^h⌉₊-1+(min (2^h) (⌊b*(2:ℚ)^h⌋₊+1)-(⌈a*(2:ℚ)^h⌉₊-1))
  simp only [M,Nat.cast_pow,Nat.cast_ofNat] at ca fl
  omega

def overlapScan (h:ℕ) (a b:ℚ):Bool:=(overlapIndices h a b).any fun j=>intersectsQ (mesh h j) a b

theorem clipped_overlap_eq (h:ℕ) (a b:ℚ):overlapScan h a b=overlapsAt h a b:=by
  apply Bool.eq_iff_iff.mpr
  simp only [overlapScan,overlapsAt,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨j,inside,hit⟩
    simp only [overlapIndices,List.mem_range'_1] at inside
    exact ⟨j,by omega,hit⟩
  · rintro ⟨j,bound,hit⟩;exact ⟨j,overlap_index bound hit,hit⟩

def clearCode (V:ℕ→ℕ→ℕ×ℕ) (h p q a b:ℕ):Bool:=
  let M:ℕ:=2^h;let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b;let z:=⌈l*M⌉₊-1
  let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2
  decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !(List.range' z (min M (⌊u*M⌋₊+1)-z)).any fun j=>
    decide (max l (max ((j:ℚ)/M) (v j)) ≤ min u (min (((j:ℚ)+1)/M) (v (j+1))))

theorem clear_code_pair {h p q a b:ℕ} (valid:clearCode vertex h p q a b=true):
    scanCode vertex true h a b p q=true ∨ scanCode vertex false h p q a b=true:=by
  have eq:clearCode vertex h p q a b=(decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !overlapScan h ((p:ℚ)/q) ((a:ℚ)/b)):=by
    simp only [clearCode,overlapScan,overlapIndices,intersectsQ,mesh,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq,clipped_overlap_eq] at valid
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at valid
  obtain ⟨⟨Q,B,P,A⟩,miss⟩:=valid
  have unit (j k:ℕ) (K:0<k) (J:j≤k):(j:ℚ)/k∈Icc 0 1:=
    ⟨by positivity,(div_le_one (by exact_mod_cast K)).mpr (by exact_mod_cast J)⟩
  have H:=miss_iff_overlap (unit p q Q P) (unit a b B A) h
  rw [scan_code_eq,scan_code_eq]
  simp only [Q,B,P,A,true_and,decide_true,Bool.true_and]
  grind
#print axioms overlap_index
#print axioms clipped_overlap_eq
#print axioms clear_code_pair
end MinkowskiSeparation.LevelTest


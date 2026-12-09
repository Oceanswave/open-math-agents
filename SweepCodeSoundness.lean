import ClippedRowEndpoints
import IntegerOrbitChains
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh
def scanCode (V:ℕ→ℕ→ℕ×ℕ):=fun (up:Bool) (h p q a b:ℕ)=>let M:ℕ:=2^h;let X:ℚ:=(p:ℚ)/q;let Y:ℚ:=(a:ℚ)/b;let T:=X*M
    let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2;let l:=if up then Y else X;let u:=if up then X else Y
    let e:=if up then decide (0<X ∧ X < v (⌈T⌉₊-1)) else decide (⌊T⌋₊+1≤M ∧ v (⌊T⌋₊+1)<X)
    let test:=fun j:ℕ=>if up then decide (0<j ∧ (j:ℚ)/M < v (j-1)) else decide (j<M ∧ v (j+1)<(j:ℚ)/M)
    let s:=⌈l*M⌉₊;decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && (decide (u<l) || (e && (List.range' s (⌊u*M⌋₊+1-s)).all test))

theorem scan_code_eq (up:Bool) (h p q a b:ℕ):
    scanCode vertex up h p q a b = (decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) &&
      fastSweep up h ((p:ℚ)/q) ((a:ℚ)/b)):=by
  have eta (u:Bool):neighborQ u h=fun j=>decide ((if u then 0 < j else j < 2^h) ∧ outQ u h j < inQ u h (if u then j-1 else j+1)):=rfl
  cases up <;> simp only [scanCode,fastSweep,edgeTest,indices,eta,outQ,inQ,coordQ,pointQ,
    Bool.false_eq_true,if_false,if_true,Nat.cast_pow,Nat.cast_ofNat,neg_lt_neg_iff]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
    <;> norm_cast <;> simp

theorem scan_code_chain (up:Bool) (h p q a b:ℕ) (valid:scanCode vertex up h p q a b=true):
    ∃cs:List (ℕ×ℕ),checkChain up a b cs p q=true:=by
  rw [scan_code_eq] at valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨Q,B,F,G⟩,pass⟩:=valid
  have unit (u v:ℕ) (hp:0<v) (fit:u≤v):(u:ℚ)/v∈Icc (0:ℚ) 1:=
    ⟨by positivity,(div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast fit)⟩
  rw [fast_sweep_eq _ _ _ _ (unit p q Q F) (unit a b B G)] at pass
  have local_:=(sweep_correct ..).mp pass
  have cov:=(row_cover_events ..).mpr ((events_local ..).mpr local_)
  obtain ⟨js,_,_,cs⟩:=(row_cover_iff ..).mp cov
  push_cast at cs
  exact ⟨rowList h js,(checkChain_correct up _ Q B).mpr cs⟩
end MinkowskiSeparation.LevelTest
#print axioms MinkowskiSeparation.LevelTest.scan_code_chain

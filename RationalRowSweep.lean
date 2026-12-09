import OneNeighborRowTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

def coordQ (up:Bool) (x:ℚ):ℚ:=if up then x else -x
def pointQ (h j:ℕ):ℚ:=((vertex h j).1:ℚ)/(vertex h j).2
def inQ (up:Bool) (h j:ℕ):ℚ:=coordQ up (pointQ h j)
def outQ (up:Bool) (h j:ℕ):ℚ:=coordQ up ((j:ℚ)/2^h)
def neighborQ (up:Bool) (h j:ℕ):Bool:=
  decide ((if up then 0 < j else j < 2^h) ∧ outQ up h j < inQ up h (if up then j-1 else j+1))

def sweep (up:Bool) (h:ℕ) (x y:ℚ):Bool:=
  let X:=coordQ up x;let Y:=coordQ up y;let js:=List.range (2^h+1)
  decide (X<Y) || (js.any (fun j=>decide (outQ up h j<X ∧ X < inQ up h j)) &&
    js.all (fun j=> !(decide (Y≤outQ up h j ∧ outQ up h j≤X)) || neighborQ up h j))

private theorem coord_cast (up:Bool) (x:ℚ):((coordQ up x:ℚ):ℝ)=coordinate up (x:ℝ):=by
  cases up <;> simp [coordQ,coordinate]
private theorem pin_cast (up:Bool) (h j:ℕ):((inQ up h j:ℚ):ℝ)=vin up h j:=by
  rw [inQ,coord_cast,vin];congr 1
  simp [pointQ,point]
private theorem pout_cast (up:Bool) (h j:ℕ):((outQ up h j:ℚ):ℝ)=vout up h j:=by
  rw [outQ,coord_cast,vout];push_cast;rfl

theorem neighborQ_correct (up:Bool) (h j:ℕ):neighborQ up h j=true ↔ neighbor up h j:=by
  rw [neighborQ,decide_eq_true_eq]
  have eq (k:ℕ):(outQ up h j < inQ up h k) ↔ vout up h j<vin up h k:=by
    rw [←pout_cast,←pin_cast,Rat.cast_lt]
  rw [eq]
  cases up <;> simp [neighbor,vout,vin,coordinate]

theorem sweep_correct (up:Bool) (h:ℕ) (x y:ℚ):
    sweep up h x y=true ↔ localRowPass up h (x:ℝ) (y:ℝ):=by
  simp only [sweep,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,neighborQ_correct,
    localRowPass,crossing,←coord_cast,←pout_cast,←pin_cast,mem_Icc,Rat.cast_lt,Rat.cast_le]
  simp only [←imp_iff_not_or]

theorem orbit_ever_rational {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℚ}
    (X:(x:ℝ)∈Icc (0:ℝ) 1) (Y:(y:ℝ)∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) (x:ℝ)) (y:ℝ)) ↔ ∃h,sweep up h x y=true:=by
  rw [orbit_ever_iff_local_row hf X Y up]
  simp only [sweep_correct]
#print axioms neighborQ_correct
#print axioms sweep_correct
#print axioms orbit_ever_rational
end MinkowskiSeparation.LevelTest

import RepeatedContactOrientation
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set

def reads (s:ℕ→Bool) (n:ℕ) (v:List Bool):Prop:=
  ∀ i (h:i<v.length),s (n+i)=v[i]

theorem reads_append {s:ℕ→Bool} {n:ℕ} {v w:List Bool} (h:reads s n (v++w)):
    reads s n v ∧ reads s (n+v.length) w:=by
  unfold reads at *
  constructor
  · intro i hi
    exact (h i (by simp;omega)).trans (List.getElem_append_left hi)
  · intro i hi
    have z:=h (v.length+i) (by simp;omega)
    simpa [List.getElem_append_right (by omega : v.length≤v.length+i),Nat.add_assoc] using z

theorem reads_matrix {s:ℕ→Bool} {n:ℕ} {v:List Bool} (h:reads s n v):
    digitsMatrix s n v.length=matrixWord v:=by
  induction v generalizing n with
  | nil=>rfl
  | cons c v ih=>
    unfold reads at h
    have f:s n=c:=(h 0 (by simp)).trans (by rfl)
    have t:reads s (n+1) v:=by
      intro i hi
      rw [show n+1+i=n+(i+1) by omega]
      exact (h (i+1) (by simp [hi])).trans (by rfl)
    rw [show (c::v).length=1+v.length by simp [Nat.add_comm],digits_join]
    rw [ih t]
    simp [digitsMatrix,matrixWord,unit_left,f]

def periodWord (v:List Bool) (b:Bool):List Bool:=v++[!b,b]
def exteriorWord (v:List Bool) (b short:Bool):List Bool:=
  let w:=periodWord v b
  if short then w++w else w++(w++w)
def surrounded (v:List Bool) (b short:Bool):List Bool:=
  let c:=exteriorWord v b short
  c.reverse++([b,!b]++(v++([!b,b]++c)))

theorem pair_matrix (b:Bool):matrixWord [b,!b]=swapWord b:=by cases b <;> decide
theorem period_matrix (v:List Bool) (b:Bool):
    matrixWord (periodWord v b)=(matrixWord v).merge (swapWord (!b)):=by
  rw [periodWord,append_matrix];simp only [←pair_matrix,Bool.not_not]
theorem exterior_matrix (v:List Bool) (b short:Bool):
    let w:=matrixWord (periodWord v b)
    matrixWord (exteriorWord v b short)=if short then squareW w else cubeW w:=by
  cases short <;> simp [exteriorWord,squareW,cubeW,append_matrix]

theorem forbidden_factors {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ j≥N,∀ (v:List Bool) (b short:Bool),let t:=trN (matrixWord (periodWord v b))
      v.reverse=v →
      (if b then 2^(2+v.length)+4≤t^2 else t^2≤2^(2+v.length)+1) →
      ¬ reads (bit x) j (surrounded v b short):=by
  obtain ⟨N,good⟩:=periodic_contact_orientation hf un fx nd peak
  refine ⟨N,?_⟩
  intro j late v b short
  dsimp only
  intro pal bad occurs
  let C:=exteriorWord v b short
  let n:=j+C.length
  let m:=n+(2+v.length)
  let s:=bit x
  change reads s j (C.reverse++([b,!b]++(v++([!b,b]++C)))) at occurs
  obtain ⟨past,o⟩:=reads_append occurs
  rw [List.length_reverse] at o
  obtain ⟨first,o⟩:=reads_append o
  obtain ⟨mid,o⟩:=reads_append o
  obtain ⟨second,fut⟩:=reads_append o
  unfold reads at first second
  have B:s n=b:=by simpa [n] using first 0 (by simp)
  have F:s (n+1)=!b:=by simpa [n] using first 1 (by simp)
  have S:s m=!b:=by simpa [m,n,Nat.add_assoc] using second 0 (by simp)
  have T:s (m+1)=b:=by simpa [m,n,Nat.add_assoc] using second 1 (by simp)
  have L:(bit x) n=b:=B
  have need:=good n (by dsimp [n];omega) v C
  dsimp only at need
  rw [L] at need
  have X:=exterior_matrix v b short
  rw [period_matrix] at X
  have rep:matrixWord C=cubeW ((matrixWord v).merge (swapWord (!b))) ∨
    matrixWord C=squareW ((matrixWord v).merge (swapWord (!b))):=by
    cases h:short
    · left;simpa [C,h] using X
    · right;simpa [C,h] using X
  have back:digitsMatrix (bit x) (n-C.length) C.length=matrixWord C.reverse:=by
    simpa [n,s] using reads_matrix past
  have inner:digitsMatrix (bit x) (n+2) v.length=matrixWord v:=by simpa [n,s] using reads_matrix mid
  have front:digitsMatrix (bit x) (m+2) C.length=matrixWord C:=by
    simpa [m,n,s,Nat.add_assoc] using reads_matrix fut
  have yes:=need pal (by dsimp [n];omega) rep F S T inner back front
  rw [period_matrix] at bad
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at yes bad <;> omega

#print axioms forbidden_factors
end MinkowskiSeparation.Swaps.Distortion


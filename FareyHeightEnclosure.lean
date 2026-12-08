import SeedExtremalHeights
import RationalJumpWord
namespace MinkowskiSeparation.Extremum
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def cap (above : Bool) (Q D : ℕ) (s : Box) : Bool :=
  if above then decide (Q*(s.j+1)*s.b < D*s.m*s.b+Q*s.m*s.a)
  else decide (Q*s.c*s.m < D*s.m*s.d+Q*s.j*s.d)

def cover (above : Bool) (Q D : ℕ) : ℕ → Box → Bool
  | 0,s=>cap above Q D s
  | h+1,s=>cap above Q D s || (cover above Q D h s.left && cover above Q D h s.right)

noncomputable def segment (s : Box) : Set ℝ:=Icc ((s.a:ℝ)/s.b) ((s.c:ℝ)/s.d)

theorem partition (s : Box) {x : ℝ} (hit : x∈segment s) : x∈segment s.left ∨ x∈segment s.right := by
  rcases le_total x ((s.a+s.c:ℕ)/(s.b+s.d:ℕ):ℝ) with lo|hi
  · exact Or.inl ⟨hit.1,lo⟩
  · exact Or.inr ⟨hi,hit.2⟩

theorem cap_valid {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s : Box} (reachable : Jump.Reach s)
    {x : ℝ} (hit : x∈segment s) (above : Bool) {Q D : ℕ} (qp : 0 < Q) (ok : cap above Q D s=true) :
    (if above then f x-x else x-f x) < (D:ℝ)/Q := by
  obtain ⟨n,i,fit,eq⟩:=reachable
  have b : 0 < (s.b:ℝ):=by rw [eq];exact_mod_cast positive n i
  have d : 0 < (s.d:ℝ):=by rw [eq];exact_mod_cast positive n (i+1)
  have m : 0 < (s.m:ℝ):=by rw [eq];change 0 < ((2^n:ℕ):ℝ);positivity
  have q : 0 < (Q:ℝ):=by exact_mod_cast qp
  obtain ⟨domL,fL⟩:=mesh_value hf fit.le
  obtain ⟨domR,fR⟩:=mesh_value hf (show i+1 ≤ 2^n by omega)
  have l : point n i ≤ x:=by rw [eq] at hit;exact hit.1
  have r : x ≤ point n (i+1):=by rw [eq] at hit;exact hit.2
  have dom : x∈Icc (0:ℝ) 1:=⟨domL.1.trans l,r.trans domR.2⟩
  have low : (s.j:ℝ)/s.m ≤ f x:=by
    have h:=Orbit.increasing hf domL dom l
    rw [fL] at h;rw [eq];simpa only [mesh,Nat.cast_pow,Nat.cast_ofNat] using h
  have high : f x ≤ ((s.j:ℝ)+1)/s.m:=by
    have h:=Orbit.increasing hf dom domR r
    rw [fR] at h;rw [eq];simpa only [mesh,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using h
  cases above with
  | true=>
    have z : (Q:ℝ)*(s.j+1)*s.b < D*s.m*s.b+Q*s.m*s.a:=by
      exact_mod_cast (of_decide_eq_true ok : Q*(s.j+1)*s.b < D*s.m*s.b+Q*s.m*s.a)
    have cmp : ((s.j:ℝ)+1)/s.m-(s.a:ℝ)/s.b < (D:ℝ)/Q:=by
      field_simp
      linarith only [z]
    simpa only [if_true] using lt_of_le_of_lt (sub_le_sub high hit.1) cmp
  | false=>
    have z : (Q:ℝ)*s.c*s.m < D*s.m*s.d+Q*s.j*s.d:=by
      exact_mod_cast (of_decide_eq_true ok : Q*s.c*s.m < D*s.m*s.d+Q*s.j*s.d)
    have cmp : (s.c:ℝ)/s.d-(s.j:ℝ)/s.m < (D:ℝ)/Q:=by
      field_simp
      linarith only [z]
    exact lt_of_le_of_lt (sub_le_sub hit.2 low) cmp

theorem cover_valid {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (above : Bool) {Q D : ℕ} (qp : 0 < Q)
    (h : ℕ) {s : Box} (reach : Jump.Reach s) {x : ℝ} (hit : x∈segment s) (ok : cover above Q D h s=true) :
    (if above then f x-x else x-f x) < (D:ℝ)/Q := by
  induction h generalizing s with
  | zero=>exact cap_valid hf reach hit above qp ok
  | succ h ih=>
    simp only [cover,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with good|⟨left,right⟩
    · exact cap_valid hf reach hit above qp good
    · rcases partition s hit with l|r
      · exact ih (Jump.left_reach reach) l left
      · exact ih (Jump.right_reach reach) r right

theorem left_sample {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s : Box} (reach : Jump.Reach s) :
    f ((s.a:ℝ)/s.b)=(s.j:ℝ)/s.m := by
  obtain ⟨n,i,hi,rfl⟩:=reach
  simpa only [mesh,point,Nat.cast_pow,Nat.cast_ofNat] using (mesh_value hf hi.le).2

#print axioms cover_valid
#print axioms left_sample
end MinkowskiSeparation.Extremum


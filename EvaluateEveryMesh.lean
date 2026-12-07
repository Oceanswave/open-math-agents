import RationalPrefixLaw
import RationalJumpBound
namespace MinkowskiSeparation.Strong
open MinkowskiSeparation.Jump

theorem mesh_evaluates (n i:ℕ) (hi:i<2^n) : Evaluates (mesh n i) n := by
  induction n generalizing i with
  | zero=>
    have e:i=0:=by simpa using hi
    subst i;exact root_evaluates
  | succ n ih=>
    have small:i/2<2^n:=by rw [pow_succ] at hi;omega
    by_cases even : i%2=0
    · have e : i=2*(i/2):=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [e];exact mesh_left ..
      rw [box_];exact evaluates_left (ih _ small)
    · have e : i=2*(i/2)+1:=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
      rw [box_];exact evaluates_right (ih _ small)

theorem evaluates_of_reach {s:Box} {n:ℕ} (h:Reach s) (scale:s.m=2^n) : Evaluates s n := by
  obtain ⟨k,i,hi,eq⟩:=h
  have e : (2:ℕ)^k=2^n:=by simpa [eq,mesh] using scale
  have kn:=Nat.pow_right_injective (by decide : 2≤2) e
  subst k;rw [eq];exact mesh_evaluates _ _ hi
end MinkowskiSeparation.Strong


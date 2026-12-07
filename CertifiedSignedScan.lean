import ConsecutiveLocks3000000
import FullFiveEquivalence
open private MinkowskiSeparation.Bisection.touch_of_sub from SiblingExtinction
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiLocalSlopes.Mesh Set

theorem no_other_of_single (n:ℕ) (one:single (16+n+1)) : ¬possible (other (registers n)):=by
  obtain ⟨j,un⟩:=one
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  obtain ⟨i,hi,hit,live⟩:=fixed_live hf (seed 0 (hx 0)) fx (16+n+1)
  have same:i=(path (n+1)).j:=cell_ne _ _ _ (Orbit.no_left_dyadic hf (unit (seed 0 (hx 0))) fx) hit (hx (n+1))
  have kept:(path (n+1)).j=j:=same.symm.trans (un i hi live)
  intro possibleOff
  rw [←encode_sibling,(sibling_shape n).1,possible_iff] at possibleOff
  obtain ⟨l,r⟩:=possibleOff
  have touch:Touch (mesh (16+n+1) (sibling n)):=MinkowskiSeparation.Bisection.touch_of_sub (discarded_seed n)
  have off:sibling n=j:=un _ (sibling_shape n).2 ⟨touch,l,by simpa only [Nat.mul_comm] using r⟩
  have eq:(path (n+1)).j=sibling n:=kept.trans off.symm
  change (if takeLeft (path n) then (path n).left else (path n).right).j=(if takeLeft (path n) then 2*(path n).j+1 else 2*(path n).j) at eq
  split at eq <;> dsimp only [Box.left,Box.right] at eq <;> omega

theorem certified_scan (n:ℕ) (hi:16+n < 3000000) :
    (possible (other (registers n)) ↔ n=0) ∧ extinct 1 (other (registers n))=true:=by
  by_cases z:n=0
  · subst n;exact ⟨⟨fun _=>rfl,fun _=>by decide +kernel⟩,by decide +kernel⟩
  · have stop:=no_other_of_single n (through3000000 (16+n+1) (by omega) (by omega))
    exact ⟨⟨fun p=>(stop p).elim,fun b=>(z b).elim⟩,by simp [stop]⟩
#print axioms certified_scan
end MinkowskiSeparation.Bisection


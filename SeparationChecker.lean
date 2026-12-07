import SeparationBranch
namespace MinkowskiSeparation
instance {Q s} : Decidable (lowQ Q s) := by unfold lowQ;infer_instance
instance {s} : Decidable (above s) := by unfold above;infer_instance
instance {s} : Decidable (below s) := by unfold below;infer_instance
instance {Q s} : Decidable (fixedL Q s) := by unfold fixedL;infer_instance
instance {Q s} : Decidable (fixedR Q s) := by unfold fixedR;infer_instance
instance {a b} : Decidable (exceptionalPair a b) := by unfold exceptionalPair;infer_instance
instance {s} : Decidable (midPass s) := by unfold midPass;infer_instance

def check (Q : ℕ) : ℕ→Box→Bool
  | 0,_=>false
  | fuel+1,s=>if lowQ Q s ∨ above s ∨ below s ∨ fixedL Q s ∨ fixedR Q s then true
    else decide (midPass s) && check Q fuel s.left && check Q fuel s.right

theorem check_sound {Q fuel s} (ok : check Q fuel s=true) : Good Q s := by
  induction fuel generalizing s with
  | zero=>simp [check] at ok
  | succ fuel ih=>
    rw [check] at ok
    split at ok
    next closed=>
      rcases closed with l|p|n|a|b
      · exact lowQ_sound l
      · exact above_sound p
      · exact below_sound n
      · exact fixedL_sound a
      · exact fixedR_sound b
    next =>
      obtain ⟨⟨m,l⟩,r⟩:=by simpa only [Bool.and_eq_true] using ok
      exact branch (of_decide_eq_true m) (ih l) (ih r)
#print axioms check_sound
end MinkowskiSeparation


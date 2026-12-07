import SeparationWindow
namespace MinkowskiSeparation
def partialRun (cut : Box→Bool) : ℕ→Box→Bool
  | 0,s=>cut s
  | n+1,s=>if cut s then true else decide (midPass s) && partialRun cut n s.left && partialRun cut n s.right

theorem partial_sound {P : Box→Prop} {cut : Box→Bool} (finish : ∀ s,cut s=true → P s)
    (combine : ∀ s, midPass s → P s.left → P s.right → P s) {n s}
    (ok : partialRun cut n s=true) : P s := by
  induction n generalizing s with
  | zero=>exact finish s ok
  | succ n ih=>
    rw [partialRun] at ok
    split at ok
    next e=>exact finish s e
    next =>
      obtain ⟨⟨m,l⟩,r⟩:=by simpa only [Bool.and_eq_true] using ok
      exact combine s (of_decide_eq_true m) (ih l) (ih r)

def finiteCut (Q : ℕ) (holes : List Box) (s : Box) : Bool :=
  decide (lowQ Q s ∨ above s ∨ below s ∨ FanL s ∨ FanR s ∨ s∈holes)

theorem finite_segment {Q holes n s} (ok : partialRun (finiteCut Q holes) n s=true)
    (resume_ : ∀ s∈holes,Good Q s) : Good Q s := by
  have finish : ∀ t, finiteCut Q holes t=true → Good Q t := by
    intro t done_
    rcases of_decide_eq_true done_ with den|high|low|l|r|member
    · exact lowQ_sound den
    · exact above_sound high
    · exact below_sound low
    · exact fan_left l
    · exact fan_right r
    · exact @resume_ t member
  exact @partial_sound (Good Q) (finiteCut Q holes) (fun t h=>@finish t h) (fun t m l r=>@branch Q t m (@l) (@r)) n s ok
end MinkowskiSeparation


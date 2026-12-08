import ForbiddenWindowDigits
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.FareyBracket
open Rauzy MinkowskiSeparation.Swaps.Distortion
noncomputable section

theorem segment_reads (s:ℕ→Bool) (p L:ℕ):reads s p (segment s p L):=by
  intro i fit
  rw [segment_digit]

theorem matching_exteriors {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t h:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (fit:h+1 < v.contextSpan) (late:h+1 ≤ t):
    let L:=v.m+v.n
    let center:=segment s (t+1) (L-2)
    let C:=center.take h
    C.length=h ∧ reads s (t-1-h) C.reverse ∧ reads s (t+L+1) C:=by
  let L:=v.m+v.n
  let center:=segment s (t+1) (L-2)
  let C:=center.take h
  change C.length=h ∧ reads s (t-1-h) C.reverse ∧ reads s (t+L+1) C
  have span:v.contextSpan < L:=by unfold contextSpan;split <;> dsimp [L] <;> have:=v.mp <;> have:=v.np <;> omega
  have hl:h≤L-2:=by omega
  have len:C.length=h:=by dsimp [C,center];simp [Nat.min_eq_left hl]
  have get (i:ℕ) (hi:i < C.length):C[i]=s (t+1+i):=by
    simp [C,center,segment]
  refine ⟨len,?_,?_⟩
  · intro i cap
    have il:i < h:=by simpa [len] using cap
    let k:=h-1-i
    have kl:k < h:=by dsimp [k];omega
    have l:k+1+1 ≤ t:=by omega
    have p:= (v.exterior_matching_digits irr short bad (r:=k+1) (by omega) (by omega)).2 l
    rw [List.getElem_reverse,get]
    change s (t-1-h+i)=s (t+1+(C.length-1-i))
    rw [len]
    have left:t-1-h+i=t-(k+1+1):=by dsimp [k];omega
    have right:t+1+(h-1-i)=t+(k+1):=by dsimp [k];omega
    rw [left,right];exact p.symm
  · intro i cap
    have il:i < h:=by rwa [len] at cap
    have p:=(v.exterior_matching_digits irr short bad (r:=i+1) (by omega) (by omega)).1
    rw [get]
    change s (t+L+1+i)=s (t+1+i)
    simpa only [show t+L+1+i=t+L+(i+1) by omega,show t+1+i=t+(i+1) by omega] using p.symm

#print axioms matching_exteriors
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.FareyBracket


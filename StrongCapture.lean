import LocalStrongSeparation
open private MinkowskiSeparation.Strong.skip_sound MinkowskiSeparation.Strong.exterior
  MinkowskiSeparation.Strong.midpoint from LocalStrongSeparation
open private MinkowskiSeparation.control from SeparationPruning
namespace MinkowskiSeparation.Strong
open OMA.S_oeis_a048820

def Captures (t s : Box) : Prop := ∀ {n i : ℕ},i<2^n → s=mesh n i →
  ∀ {f : ℝ→ℝ},IsMinkowskiQuestionMark f → ∀ p q : ℕ, Interior s p q → region ((p:ℝ)/q) →
    |f ((p:ℝ)/q)-(p:ℝ)/q| ≤ 1/(q:ℝ)^2 → Interior t p q ∧
    (t.j:ℝ)/t.m ≤ f ((p:ℝ)/q) ∧ f ((p:ℝ)/q) ≤ ((t.j:ℝ)+1)/t.m

private theorem at_capture (s:Box) : Captures s s := by
  intro n i hi es f hf p q h _ _
  exact ⟨h,MinkowskiSeparation.control hi es hf h⟩

private theorem finished {s t} (ok:∀ Q,Goal Q s) : Captures t s := by
  intro n i hi es f hf p q h win bad
  exact (not_lt_of_ge bad (ok q hi es hf p q le_rfl h win)).elim

private theorem children {s t} (pass : mid s) (l : Captures t s.left) (r : Captures t s.right) : Captures t s := by
  intro n i hi es f hf p q h win bad
  rcases lt_trichotomy (p*(s.b+s.d)) ((s.a+s.c)*q) with low|e|high
  · apply l (n:=n+1) (i:=2*i) (by rw [pow_succ];omega) (by rw [mesh_left,←es]) hf p q _ win bad
    exact ⟨h.bp,Nat.add_pos_left h.bp _,Nat.mul_pos (by decide) h.mp,h.qp,h.first,low,
      (by change s.b*(s.a+s.c)=s.a*(s.b+s.d)+1;nlinarith only [h.determinant])⟩
  · exact (not_lt_of_ge bad (MinkowskiSeparation.Strong.midpoint h pass e hi es hf win)).elim
  · apply r (n:=n+1) (i:=2*i+1) (by rw [pow_succ];omega) (by rw [mesh_right,←es]) hf p q _ win bad
    exact ⟨Nat.add_pos_left h.bp _,h.dp,Nat.mul_pos (by decide) h.mp,h.qp,(by simpa only [Box.right,Nat.mul_comm p] using high),h.last,
      (by change (s.b+s.d)*s.c=(s.a+s.c)*s.d+1;nlinarith only [h.determinant])⟩

def captureCheck (t:Box) : ℕ→Box→Bool
  | 0,_=>false
  | n+1,s=>if skip s ∨ up s ∨ down s ∨ (s.m=t.m ∧ s=t) then true
    else decide (mid s) && captureCheck t n s.left && captureCheck t n s.right

theorem capture_sound {t n s} (ok:captureCheck t n s=true) : Captures t s := by
  induction n generalizing s with
  | zero=>simp [captureCheck] at ok
  | succ n ih=>
    rw [captureCheck] at ok
    split at ok
    next cut=>
      rcases cut with skip_|u|d|⟨_,rfl⟩
      · exact finished (fun _=>@MinkowskiSeparation.Strong.skip_sound _ _ skip_)
      · exact finished (fun _=>@MinkowskiSeparation.Strong.exterior _ _ (Or.inl u))
      · exact finished (fun _=>@MinkowskiSeparation.Strong.exterior _ _ (Or.inr d))
      · exact at_capture _
    next =>
      obtain ⟨⟨m,l⟩,r⟩:=by simpa only [Bool.and_eq_true] using ok
      exact @children s t (of_decide_eq_true m) (@ih _ l) (@ih _ r)

theorem coordinates {t p q} (h:Interior t p q) :
    ∃ u v:ℕ,0<u ∧ 0<v ∧ p=t.a*u+t.c*v ∧ q=t.b*u+t.d*v := by
  let u:=t.c*q-p*t.d
  let v:=t.b*p-t.a*q
  have lo:=h.first
  have hi:=h.last
  have eu : p*t.d+u=t.c*q:=by dsimp [u];omega
  have ev : t.a*q+v=t.b*p:=by dsimp [v];omega
  refine ⟨u,v,by dsimp [u];omega,by dsimp [v];omega,?_,?_⟩
  · nlinarith only [congrArg (·*p) h.determinant,congrArg (t.a*·) eu,congrArg (t.c*·) ev]
  · nlinarith only [congrArg (·*q) h.determinant,congrArg (t.b*·) eu,congrArg (t.d*·) ev]
end MinkowskiSeparation.Strong


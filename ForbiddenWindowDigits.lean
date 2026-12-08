import ForbiddenExteriorCopies
import ForbiddenMatchedWord
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace FareyBracket
open Rauzy
open scoped Classical
noncomputable section

def segment (s:ℕ→Bool) (t d:ℕ):List Bool:=List.ofFn (fun i:Fin d=>s (t+i.val))
@[simp] theorem segment_size (s:ℕ→Bool) (t d:ℕ):(segment s t d).length=d:=by simp [segment]
theorem segment_digit (s:ℕ→Bool) (t d i:ℕ) (fit:i < (segment s t d).length):
    (segment s t d)[i]=s (t+i):=by simp [segment]

theorem symmetric_digit {α:ℝ} {s:ℕ→Bool} {t L:ℕ} (short:shortCounts α (zeroPrefix s) L)
    (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) L) {i:ℕ} (fit:i < L):
    s (t+i)=s (t+(L-i-1)):=by
  let P:=subcounts (zeroPrefix s) t
  have z:P 0=0:=by simp [P,subcounts]
  have rev:=minimal_forbidden_palindrome z (short.proper t) bad fit
  have f:=zero_delta s t i
  have g:=zero_delta s t (L-i-1)
  rw [show L-i-1+1=L-i by omega] at g
  change P (i+1)-P i=_ at f
  change P (L-i)-P (L-i-1)=_ at g
  cases b:s (t+i) <;> cases c:s (t+(L-i-1)) <;> simp [b,c] at f g ⊢ <;> omega

theorem central_palindrome {α:ℝ} {s:ℕ→Bool} {t L:ℕ} (short:shortCounts α (zeroPrefix s) L)
    (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) L):
    (segment s (t+1) (L-2)).reverse=segment s (t+1) (L-2):=by
  apply List.ext_getElem
  · simp
  · intro i a b
    have fit:i < L-2:=by simpa using b
    rw [List.getElem_reverse,segment_digit,segment_digit,segment_size]
    have rev:=symmetric_digit short bad (show i+1 < L by omega)
    simpa only [show t+1+(L-2-1-i)=t+(L-(i+1)-1) by omega,show t+1+i=t+(i+1) by omega] using rev.symm

theorem forbidden_boundary_digits {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (room:1 < v.contextSpan) (late:1≤t):
    (s t=decide (¬v.upperFailure)) ∧ s (t-1)=!(s t) ∧ s (t+(v.m+v.n))=!(s t) ∧
    s (t+(v.m+v.n-1))=s t:=by
  let L:=v.m+v.n
  let Q:=zeroPrefix s
  obtain ⟨a,b⟩:=v.exterior_offset irr short bad (by decide : 0 < 1) room
  have back:=b late
  have count (n:ℕ):subcounts Q n 1=if s n then 0 else 1:=by
    have e:=zero_delta s n 0
    simpa [Q,subcounts] using e
  rw [count,count] at a back
  have rev:s (t+(L-1))=s t:=by
    have lp:0 < L:=by dsimp [L];have:=v.mp;omega
    simpa using (symmetric_digit short bad (show 0 < v.m+v.n from lp)).symm
  change (s t=decide (¬v.upperFailure)) ∧ s (t-1)=!(s t) ∧ s (t+L)=!(s t) ∧ s (t+(L-1))=s t
  change (if s t then (0:ℤ) else 1)=(if s (t+L) then 0 else 1)+v.contextOffset at a
  by_cases side:v.upperFailure <;> cases u:s t <;> cases w:s (t-1) <;> cases z:s (t+L) <;>
    simp [side,u,w,z,contextOffset] at a back ⊢ <;> first | omega | simpa [u] using rev

#print axioms central_palindrome
#print axioms forbidden_boundary_digits
end
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


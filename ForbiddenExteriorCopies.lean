import ForcedPalindromeContext
import InitialFactorTable
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace FareyBracket
open Rauzy
open scoped Classical
noncomputable section

def upperFailure {α:ℝ} (v:FareyBracket α):Prop:=((v.m+v.n:ℕ):ℝ)*α < (v.a+v.b:ℤ)
def contextSpan {α:ℝ} (v:FareyBracket α):ℕ:=if v.upperFailure then v.m else v.n
def contextOffset {α:ℝ} (v:FareyBracket α):ℤ:=if v.upperFailure then 1 else -1

theorem exterior_offset {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} {t:ℕ}
    (short:shortCounts α Q (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts Q t) (v.m+v.n))
    {r:ℕ} (rp:0 < r) (fit:r < v.contextSpan):
    subcounts Q t r=subcounts Q (t+(v.m+v.n)) r+v.contextOffset ∧
    (r ≤ t → subcounts Q t r=subcounts Q (t-r) r+v.contextOffset):=by
  let L:=v.m+v.n
  let P:=subcounts Q t
  have z:P 0=0:=by simp [P,subcounts]
  have shape:=(v.unique_forbidden_profile irr).2.2 P z (short.proper t) bad
  have outside:=v.forced_exterior irr short bad
  have m:v.m < L:=by dsimp [L];have:=v.np;omega
  have n:v.n < L:=by dsimp [L];have:=v.mp;omega
  have diff:=ceil_floor_gap irr rp
  by_cases side:v.upperFailure
  · rw [contextSpan,if_pos side] at fit
    change (L:ℝ)*α < (v.a+v.b:ℤ) at side
    rw [if_pos side] at shape outside
    have a:=shape r (fit.trans m).le
    rw [upperProfile,if_neg rp.ne',if_neg (fit.trans m).ne] at a
    obtain ⟨b,c⟩:=outside r rp fit
    change subcounts Q (t+L) r=⌊(r:ℝ)*α⌋ at b
    change P r=_ at a
    change P r=subcounts Q (t+L) r+v.contextOffset ∧ (r≤t → P r=subcounts Q (t-r) r+v.contextOffset)
    simp only [contextOffset,if_pos (show v.upperFailure from side)]
    exact ⟨by omega,fun h=>by have:=c h;omega⟩
  · rw [contextSpan,if_neg side] at fit
    change ¬(L:ℝ)*α < (v.a+v.b:ℤ) at side
    rw [if_neg side] at shape outside
    have a:=shape r (fit.trans n).le
    rw [lowerProfile,if_neg rp.ne',if_neg (fit.trans n).ne] at a
    obtain ⟨b,c⟩:=outside r rp fit
    change subcounts Q (t+L) r=⌈(r:ℝ)*α⌉ at b
    change P r=_ at a
    change P r=subcounts Q (t+L) r+v.contextOffset ∧ (r≤t → P r=subcounts Q (t-r) r+v.contextOffset)
    simp only [contextOffset,if_neg (show ¬v.upperFailure from side)]
    exact ⟨by omega,fun h=>by have:=c h;omega⟩

theorem exterior_matching_digits {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    {r:ℕ} (rp:0 < r) (fit:r+1 < v.contextSpan):
    s (t+r)=s (t+(v.m+v.n)+r) ∧ (r+1≤t → s (t+r)=s (t-(r+1))):=by
  let L:=v.m+v.n
  let Q:=zeroPrefix s
  have ⟨a,b⟩:=v.exterior_offset irr short bad rp (by omega : r<v.contextSpan)
  have ⟨c,d⟩:=v.exterior_offset irr short bad (Nat.succ_pos r) fit
  change subcounts Q t r=subcounts Q (t+L) r+_ at a
  change subcounts Q t (r+1)=subcounts Q (t+L) (r+1)+_ at c
  have u:=zero_delta s t r
  have w:=zero_delta s (t+L) r
  change subcounts Q t (r+1)-subcounts Q t r=_ at u
  change subcounts Q (t+L) (r+1)-subcounts Q (t+L) r=_ at w
  constructor
  · change s (t+r)=s (t+L+r)
    cases i:s (t+r) <;> cases j:s (t+L+r) <;> simp [i,j] at u w ⊢ <;> omega
  · intro rt
    have old:=b (by omega)
    have new_:=d rt
    have one:=zero_delta s (t-(r+1)) 0
    simp only [Nat.add_zero,Nat.zero_add] at one
    have join:=subcounts_join Q (t-(r+1)) 1 r
    rw [show t-(r+1)+1=t-r by omega,Nat.add_comm 1 r] at join
    change subcounts Q t r=subcounts Q (t-r) r+_ at old
    change subcounts Q t (r+1)=subcounts Q (t-(r+1)) (r+1)+_ at new_
    have first:subcounts Q (t-(r+1)) 1=if s (t-(r+1)) then 0 else 1:=by
      simpa [Q,subcounts] using one
    cases i:s (t+r) <;> cases j:s (t-(r+1)) <;> simp [i,j] at u first ⊢ <;> omega

#print axioms exterior_offset
#print axioms exterior_matching_digits
end
end FareyBracket
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


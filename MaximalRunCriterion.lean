import FiveEqualAtFailure
import SiblingDenominatorEquation
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiSeparation.CenterGrowth

def goesLeft (n:ℕ):Bool:=decide (takeLeft (path n))
def sidePair (leftward:Bool) (s:Registers):ℤ×ℤ:=
  if leftward then (s.1,s.2.2.1) else (s.2.1,s.2.2.2)

theorem offset_bounds (n:ℕ) (side:Bool):
    0 < (sidePair side (registers n)).2 ∧ (sidePair side (registers n)).2 < (sidePair side (registers n)).1:=by
  let s:=registers n
  have a:0 < s.2.2.1:=by
    change 0 < (registers n).2.2.1
    rw [←encode_path]
    change 0 < ((path n).m:ℤ)*(path n).a-((path n).j:ℤ)*(path n).b
    apply sub_pos.mpr;exact_mod_cast (strict_signs n).1
  have h:0 < s.2.2.2:=by
    change 0 < (registers n).2.2.2
    rw [←encode_path]
    change 0 < (((path n).j:ℤ)+1)*(path n).d-((path n).m:ℤ)*(path n).c
    apply sub_pos.mpr;exact_mod_cast (strict_signs n).2
  have ar:=area_along_path n
  change s.1*s.2.1-s.1*s.2.2.2-s.2.1*s.2.2.1=(2:ℤ)^(16+n) at ar
  have pos:0 < (2:ℤ)^(16+n):=by positivity
  obtain ⟨bp,dp⟩:=den_positive n
  change 0 < s.1 at bp
  change 0 < s.2.1 at dp
  cases side
  · refine ⟨h,?_⟩;change s.2.2.2<s.2.1
    by_contra! bad
    nlinarith only [ar,pos,mul_le_mul_of_nonneg_left bad bp.le,mul_nonneg dp.le a.le]
  · refine ⟨a,?_⟩;change s.2.2.1<s.1
    by_contra! bad
    nlinarith only [ar,pos,mul_le_mul_of_nonneg_left bad dp.le,mul_nonneg bp.le h.le]

private theorem step_pair (n:ℕ):let u:=sidePair (goesLeft n) (registers n)
    sidePair (goesLeft n) (registers (n+1))=(u.1,2*u.2):=by
  have eq:midpoint (registers n) ≤ 0 ↔ takeLeft (path n):=by rw [←encode_path];exact signed_decision _
  change sidePair (goesLeft n) (next (registers n))=_
  by_cases h:takeLeft (path n)
  · simp [goesLeft,h,next,eq.mpr h,sidePair,left]
  · have neg:¬midpoint (registers n) ≤ 0:=fun w=>h (eq.mp w)
    simp [goesLeft,h,next,neg,sidePair,right]

theorem direction_changes (n:ℕ) (side:Bool):∃ t:ℕ,goesLeft (n+t)≠side:=by
  by_contra! stays
  let p:=sidePair side (registers n)
  have run (t:ℕ):sidePair side (registers (n+t))=(p.1,(2:ℤ)^t*p.2):=by
    induction t with
    | zero=>simp [p]
    | succ t ih=>
      have step:=step_pair (n+t)
      dsimp only at step;rw [stays t,ih] at step
      rw [←Nat.add_assoc,step,pow_succ];simp only;congr 1 <;> ring
  obtain ⟨t,big⟩:=pow_unbounded_of_one_lt p.1 (by norm_num : (1:ℤ)<2)
  have small:=(offset_bounds (n+t) side).2
  rw [run] at small
  have one:1 ≤ p.2:=(offset_bounds n side).1
  have mul: (2:ℤ)^t ≤ 2^t*p.2:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0≤(2:ℤ)^t by positivity)
  exact (not_lt_of_ge (mul.trans small.le)) big

def sameFive (n:ℕ) (side:Bool):Prop:=tailWord n 5=if side then 0 else 31

private theorem order_of_five (n:ℕ):
    (sameFive n true → (path n).b ≤ (path n).d) ∧ (sameFive n false → (path n).d ≤ (path n).b):=by
  cases n with
  | zero=>unfold sameFive tailWord;decide +kernel
  | succ k=>
    unfold sameFive tailWord
    rw [path];split <;> simp only [Box.left,Box.right,if_true,if_false,Bool.false_eq_true] <;> norm_num <;> omega

theorem continue_five {n:ℕ} {side:Bool} (five:sameFive n side) (dir:goesLeft n=side) (weak:¬strong n):
    sameFive (n+1) side ∧ ¬strong (n+1):=by
  have scale:4*2^(16+(n+1))=2*(4*2^(16+n)):=by rw [←Nat.add_assoc,pow_succ];ring
  have old:pathArea n ≤ 4*2^(16+n):=le_of_not_gt weak
  cases side
  · have h:¬takeLeft (path n):=by simpa [goesLeft] using dir
    have ord:=(order_of_five n).2 five
    change (path n).j%32=31 at five
    constructor
    · change (path (n+1)).j%32=31
      rw [path,if_neg h];change (2*(path n).j+1)%32=31;omega
    · apply not_lt_of_ge
      rw [scale]
      apply le_trans _ (Nat.mul_le_mul_left 2 old)
      unfold pathArea;rw [path,if_neg h]
      dsimp only [Box.right];nlinarith only [Nat.mul_le_mul_right (path n).d ord]
  · have h:takeLeft (path n):=by simpa [goesLeft] using dir
    have ord:=(order_of_five n).1 five
    change (path n).j%32=0 at five
    constructor
    · change (path (n+1)).j%32=0
      rw [path,if_pos h];change (2*(path n).j)%32=0;omega
    · apply not_lt_of_ge
      rw [scale]
      apply le_trans _ (Nat.mul_le_mul_left 2 old)
      unfold pathArea;rw [path,if_pos h]
      dsimp only [Box.left];nlinarith only [Nat.mul_le_mul_right (path n).b ord]

theorem test_at_switches (checked:∀ n:ℕ,5715804<16+n → ∀ side:Bool,sameFive n side → goesLeft n≠side → strong n):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_of_run_ends
  intro n late word
  by_contra weak
  have sideExists:∃ side:Bool,sameFive n side:=by
    rcases word with z|o
    · exact ⟨true,z⟩
    · exact ⟨false,o⟩
  obtain ⟨side,five⟩:=sideExists
  have d:=direction_changes n side
  let t:=Nat.find d
  have before (j:ℕ) (lt:j<t):goesLeft (n+j)=side:=not_not.mp (Nat.find_min d lt)
  have travel (j:ℕ) (up:j≤t):sameFive (n+j) side ∧ ¬strong (n+j):=by
    induction j with
    | zero=>exact ⟨five,weak⟩
    | succ j ih=>
      obtain ⟨prev,small⟩:=ih (by omega)
      exact continue_five prev (before j (by omega)) small
  obtain ⟨final_,bad⟩:=travel t le_rfl
  exact bad (checked (n+t) (by omega) side final_ (Nat.find_spec d))

#print axioms direction_changes
#print axioms test_at_switches
end MinkowskiSeparation.Bisection.Fourfold

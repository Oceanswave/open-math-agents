import SharpFanCut
import FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FiniteFan.fan MinkowskiSeparation.Bisection.FiniteFan.fan_succ from FiniteFanCutoff
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection

private theorem left_area (s:Registers):area (left s)=2*area s:=by
  rcases s with ⟨b,d,l,h⟩;simp only [area,left,midpoint];ring
private theorem right_area (s:Registers):area (right s)=2*area s:=by
  rcases s with ⟨b,d,l,h⟩;simp only [area,right,midpoint];ring
private def signedState (s:Registers):Prop:=0 < s.1 ∧ 0 < s.2.1 ∧ 0 < area s ∧
    0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2

private theorem signed_possible {s:Registers} (h:signedState s):possible s:=by
  obtain ⟨b,d,ar,l,r⟩:=h
  unfold area at ar
  constructor
  · by_contra! bad
    have z:=mul_lt_mul_of_pos_left bad d
    nlinarith only [z,ar,mul_nonneg b.le r]
  · by_contra! bad
    have z:=mul_lt_mul_of_pos_left bad b
    nlinarith only [z,ar,mul_nonneg d.le l]

private theorem signed_next {s:Registers} (h:signedState s):signedState (next s):=by
  obtain ⟨b,d,ar,l,r⟩:=h
  unfold next
  split
  · rename_i side;exact ⟨b,add_pos b d,(left_area s).trans_gt (by positivity),by change 0 ≤ 2*s.2.2.1;omega,neg_nonneg.mpr side⟩
  · rename_i side;exact ⟨add_pos b d,d,(right_area s).trans_gt (by positivity),le_of_not_ge side,by change 0 ≤ 2*s.2.2.2;omega⟩

theorem signed_persistent {s:Registers} (h:signedState s):persistent s:=by
  intro k
  induction k generalizing s with
  | zero=>simp [signed_possible h]
  | succ k ih=>
    have sub:=ih (signed_next h)
    rw [extinct_succ]
    unfold next at sub
    split at sub <;> simp [signed_possible h,sub]

private theorem lift_child {s:Registers} (ok:possible s) (root:persistent (left s) ∨ persistent (right s)):persistent s:=by
  intro k;cases k with
  | zero=>simp [ok]
  | succ t=>rw [extinct_succ];rcases root with l|r <;> first | simp [ok,l t] | simp [ok,r t]

private theorem switch_edge (a:ℕ→ℤ) (start:0 ≤ a 0) {k:ℕ} (late:0 < k) (hit:a k ≤ 0):
    ∃ j:ℕ,j < k ∧ 0 ≤ a j ∧ a (j+1) ≤ 0:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases good:0 ≤ a k
    · exact ⟨k,by omega,good,hit⟩
    · have nz:k≠0:=by rintro rfl;exact good start
      obtain ⟨j,lt,p,q⟩:=ih (Nat.pos_of_ne_zero nz) (by omega)
      exact ⟨j,by omega,p,q⟩

theorem fan_witness {e w m g:ℤ} {i:ℕ} (ep:0 < e) (wp:0 < w) (gp:0 ≤ g)
    (start:0 ≤ e-m) (ar:0 < area (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0)) (ip:0 < i)
    (hit:e+(i:ℤ)*w ≤ (2:ℤ)^i*(m-(i:ℤ)*g)):persistent (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0):=by
  let F:=MinkowskiSeparation.Bisection.FiniteFan.fan e w m g
  have bound:(i:ℤ)*g < m:=by
    have rhs:0 < (2:ℤ)^i*(m-(i:ℤ)*g):=(add_pos_of_pos_of_nonneg ep (mul_nonneg (Nat.cast_nonneg _) wp.le)).trans_le hit
    exact sub_pos.mp (pos_of_mul_pos_right rhs (by positivity))
  have good (j:ℕ) (le:j ≤ i):possible (F j):=by
    have order:(j:ℤ)*g ≤ (i:ℤ)*g:=mul_le_mul_of_nonneg_right (by exact_mod_cast le) gp
    have power:0 ≤ (2:ℤ)^j:=by positivity
    constructor
    · change e+j*w+2^j*((j:ℤ)*g-m) ≤ e+j*w
      linarith only [mul_nonpos_of_nonneg_of_nonpos power (by omega : (j:ℤ)*g-m ≤ 0)]
    · change -(2:ℤ)^j*g ≤ w
      nlinarith only [mul_nonneg power gp,wp]
  have positiveArea (j:ℕ):0 < area (F j):=by
    induction j with
    | zero=>exact ar
    | succ j ih=>rw [show F (j+1)=right (F j) from MinkowskiSeparation.Bisection.FiniteFan.fan_succ ..,right_area];positivity
  have low:(F i).2.2.1 ≤ 0:=by
    change e+i*w+2^i*((i:ℤ)*g-m) ≤ 0
    linarith only [hit,show (2:ℤ)^i*((i:ℤ)*g-m)= -(2^i*(m-(i:ℤ)*g)) by ring]
  obtain ⟨j,ji,leftpos,nextneg⟩:=switch_edge (fun k=>(F k).2.2.1) (by simpa [F,MinkowskiSeparation.Bisection.FiniteFan.fan] using start) ip low
  have nextid:F (j+1)=right (F j):=MinkowskiSeparation.Bisection.FiniteFan.fan_succ ..
  change (F (j+1)).2.2.1 ≤ 0 at nextneg
  rw [nextid] at nextneg
  change midpoint (F j) ≤ 0 at nextneg
  have outer:0 < (F j).1:=add_pos_of_pos_of_nonneg ep (mul_nonneg (Nat.cast_nonneg j) wp.le)
  have signed:signedState (left (F j)):=⟨outer,add_pos outer wp,
    (left_area _).trans_gt (by have:=positiveArea j;positivity),
    by change 0 ≤ 2*(F j).2.2.1;linarith only [leftpos],neg_nonneg.mpr nextneg⟩
  have survives:persistent (F j):=lift_child (good j ji.le) (Or.inl (signed_persistent signed))
  have back (k:ℕ) (bound_:k ≤ i) (h:persistent (F k)):persistent (F 0):=by
    induction k with
    | zero=>exact h
    | succ k ih=>
      rw [show F (k+1)=right (F k) from MinkowskiSeparation.Bisection.FiniteFan.fan_succ ..] at h
      exact ih (by omega) (lift_child (good k (by omega)) (Or.inr h))
  exact back j ji.le survives
#print axioms fan_witness
end MinkowskiSeparation.Bisection.FanDecision


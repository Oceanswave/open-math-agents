import FanProbeEquivalence
import FiniteFanCutoff
import FanCounterexample
open private MinkowskiSeparation.Bisection.FiniteFan.fan MinkowskiSeparation.Bisection.FiniteFan.fan_succ from FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FanDecision.lift_child from FanCounterexample
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection

private theorem extinct_later {s:Registers} {k:ℕ} (dead:extinct k s=true):extinct (k+1) s=true:=by
  induction k generalizing s with
  | zero=>
    by_cases ok:possible s
    · simp [ok] at dead
    · simp [ok]
  | succ k ih=>
    by_cases ok:possible s
    · simp only [extinct_succ,decide_eq_true ok,Bool.not_true,Bool.false_or,Bool.and_eq_true] at dead ⊢
      exact ⟨ih dead.1,ih dead.2⟩
    · simp [ok]

private theorem later {s:Registers} {k t:ℕ} (le:k ≤ t) (dead:extinct k s=true):extinct t s=true:=by
  induction t,le using Nat.le_induction with
  | base=>exact dead
  | succ t le ih=>exact extinct_later ih

private theorem some_child {s:Registers} (alive:persistent s):persistent (left s) ∨ persistent (right s):=by
  by_contra! neither
  obtain ⟨l,lo⟩:=not_forall.mp neither.1
  obtain ⟨r,ro⟩:=not_forall.mp neither.2
  have a:extinct l (left s)=true:=by cases h:extinct l (left s) <;> simp_all
  have b:extinct r (right s)=true:=by cases h:extinct r (right s) <;> simp_all
  have root:=alive (max l r+1)
  rw [extinct_succ,later (le_max_left l r) a,later (le_max_right l r) b] at root
  simp at root

private theorem possible_of_persistent {s:Registers} (alive:persistent s):possible s:=by
  by_contra no;have v:=alive 0;simp [no] at v

theorem jump_three {e w m g:ℤ} {i:ℕ} (ep:0 ≤ e) (wp:0 ≤ w) (ib:2 ≤ i)
    (room:((i:ℤ)+8)*g ≤ m) (hit:hitAt 2 e w m g i):hitAt 1 e w m g (i+3):=by
  let u:=m-(i:ℤ)*g
  let D:=e+(i:ℤ)*w
  let P:ℤ:=2^i
  have pn:0 ≤ P:=by dsimp [P];positivity
  have enough:2*w ≤ D:=by
    dsimp only [D];linarith only [mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by exact_mod_cast ib) wp,ep]
  have mass:5*u ≤ 8*(u-3*g):=by dsimp only [u];nlinarith only [room]
  have gain:=mul_le_mul_of_nonneg_left mass pn
  change D ≤ 2*P*u at hit
  have bound:D+3*w ≤ (P*8)*(u-3*g):=by nlinarith only [hit,enough,gain]
  unfold hitAt;rw [one_mul,Nat.cast_add,Nat.cast_ofNat,pow_add];norm_num
  dsimp only [D,P,u] at bound
  nlinarith only [bound]

def fanState (e w m g:ℤ) (i:ℕ):Registers:=
  (e+i*w,w,e+i*w+(2:ℤ)^i*((i:ℤ)*g-m),-(2:ℤ)^i*g)
private theorem fan_move (e w m g:ℤ) (i:ℕ):fanState e w m g (i+1)=right (fanState e w m g i):=
  MinkowskiSeparation.Bisection.FiniteFan.fan_succ ..

theorem persistent_fan_iff {e w m g:ℤ} {t:ℕ} (ep:0 < e) (wp:0 < w) (gp:0 ≤ g)
    (floor_:(t:ℤ)*g ≤ m) (stop:m < ((t:ℤ)+1)*g):
    persistent (fanState e w m g 0) ↔ ∃ i:ℕ,i ≤ t ∧ persistent (left (fanState e w m g i)):=by
  let F:=fanState e w m g
  have possible_ (i:ℕ) (it:i ≤ t):possible (F i):=by
    have room:((i:ℤ)*g-m) ≤ 0:=by
      have u:=mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ t by exact_mod_cast it) gp;omega
    constructor
    · change e+i*w+2^i*((i:ℤ)*g-m) ≤ e+i*w
      linarith only [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 2^i by positivity) room]
    · change -(2:ℤ)^i*g ≤ w
      nlinarith only [mul_nonneg (show (0:ℤ) ≤ 2^i by positivity) gp,wp]
  constructor
  · intro start;by_contra! none
    have all (i:ℕ) (hi:i ≤ t+1):persistent (F i):=by
      induction i with
      | zero=>exact start
      | succ i ih=>
        rcases some_child (ih (by omega)) with l|r
        · exact (none i (by omega) l).elim
        · rw [show F (i+1)=right (F i) from fan_move ..];exact r
    have no:=(possible_of_persistent (all (t+1) le_rfl)).1
    change e+((t+1:ℕ):ℤ)*w+2^(t+1)*(((t+1:ℕ):ℤ)*g-m) ≤ e+((t+1:ℕ):ℤ)*w at no
    rw [Nat.cast_add,Nat.cast_one] at no
    have z:=mul_pos (show (0:ℤ) < 2^(t+1) by positivity) (sub_pos.mpr stop)
    linarith only [no,z]
  · rintro ⟨i,it,h⟩
    have back (j:ℕ) (jt:j ≤ t) (alive:persistent (F j)):persistent (F 0):=by
      induction j with
      | zero=>exact alive
      | succ j ih=>
        rw [show F (j+1)=right (F j) from fan_move ..] at alive
        exact ih (by omega) (MinkowskiSeparation.Bisection.FanDecision.lift_child (possible_ j (by omega)) (Or.inr alive))
    exact back i it (MinkowskiSeparation.Bisection.FanDecision.lift_child (possible_ i it) (Or.inl h))

theorem ten_branches {e w m g:ℤ} {t:ℕ} (ep:0 < e) (wp:0 < w) (gp:0 ≤ g)
    (fits:(t:ℤ)*g ≤ m) (stop:m < ((t:ℤ)+1)*g)
    (no:∀ j:ℕ,0 < j → j ≤ t → nearEnd t j → ¬hitAt 1 e w m g j):
    persistent (fanState e w m g 0) ↔
      ∃ i:ℕ,i ≤ t ∧ (i ≤ 1 ∨ t < i+8) ∧ persistent (left (fanState e w m g i)):=by
  rw [persistent_fan_iff ep wp gp fits stop]
  constructor
  · rintro ⟨i,it,p⟩
    refine ⟨i,it,?_,p⟩
    by_contra! far
    have edge:=(possible_of_persistent p).1
    change 2*(e+i*w+2^i*((i:ℤ)*g-m)) ≤ e+i*w at edge
    have hit:hitAt 2 e w m g i:=by unfold hitAt;nlinarith only [edge]
    have room:((i:ℤ)+8)*g ≤ m:=(mul_le_mul_of_nonneg_right (by exact_mod_cast far.2) gp).trans fits
    have red:=jump_three ep.le wp.le (by omega : 2 ≤ i) room hit
    obtain ⟨j,ij,jt,near,r⟩:=maximal_probe (by decide : (0:ℤ) ≤ 1) ep.le wp.le gp fits (by omega : i+3 ≤ t) red
    exact no j (by omega) jt near r
  · rintro ⟨i,it,_,p⟩;exact ⟨i,it,p⟩
#print axioms jump_three
#print axioms ten_branches
end MinkowskiSeparation.Bisection.FanDecision


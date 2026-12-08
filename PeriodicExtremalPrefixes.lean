import BinaryRationalShadow
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Chords Chords.BirthFan

def shadowBudget (D:ℕ):ℕ:=2*D+Nat.log 2 (ageFromBits D+4)

theorem shadow_length {D q N:ℕ} (small:q<2^D) (bound:2^N≤(ageFromBits D+4)*q^2):
    N ≤ shadowBudget D:=by
  let A:=ageFromBits D+4
  have ap:0<A:=by dsimp[A];omega
  have high:A<2^(Nat.log 2 A+1):=Nat.lt_pow_succ_log_self (by decide) A
  have sq:q^2≤(2^D)^2:=Nat.pow_le_pow_left small.le 2
  have strict:2^N<2^(shadowBudget D+1):=calc
    _ ≤ A*(2^D)^2:=bound.trans (Nat.mul_le_mul_left A sq)
    _ < 2^(Nat.log 2 A+1)*(2^D)^2:=Nat.mul_lt_mul_of_pos_right high (by positivity)
    _ = 2^(shadowBudget D+1):=by
      change _=2^(2*D+Nat.log 2 A+1)
      rw [show 2*D+Nat.log 2 A+1=(Nat.log 2 A+1)+(D*2) by omega,pow_add (2:ℕ) (Nat.log 2 A+1) (D*2),pow_mul]
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict)

theorem periodic_extremal_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {n h k i t:ℕ} (hp:0<h) (tfit:t<2^h) (big:12≤n+h) (late:16≤n+h*k)
    (repeat_:address x (n+h*k)=repeatedIndex (2^h) t i k):
    n+h*k ≤ shadowBudget (n+h):=by
  have pp:1<2^h:=Nat.one_lt_two_pow hp.ne'
  let q:=2^n*(2^h-1)
  have qp:0<q:=Nat.mul_pos (Nat.two_pow_pos n) (by omega)
  have small:q<2^(n+h):=by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos n)
  obtain ⟨l,r⟩:=repeated_rational n i h t k tfit
  rw [←repeat_] at l r
  exact shadow_length small (address_rational_shadow hf win fx side qp late big small l r)

private theorem budget_lt_cube {h:ℕ} (big:12≤h):shadowBudget h<3*h:=by
  have power:∀t:ℕ,3*(t+12)+18<2^(t+12):=by
    intro t
    induction t with
    | zero=>decide
    | succ t ih=>rw [show t+1+12=(t+12)+1 by omega,pow_succ];omega
  have l:=Nat.log_le_self 2 (h+4)
  have cap:ageFromBits h+4≤3*h+18:=by unfold ageFromBits;omega
  have p:=power (h-12)
  rw [Nat.sub_add_cancel big] at p
  have last:=Nat.log_lt_of_lt_pow (by omega : ageFromBits h+4≠0) (cap.trans_lt p)
  unfold shadowBudget;omega

theorem large_initial_cube_excluded {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {h t:ℕ} (big:12≤h) (fit:t<2^h):
    address x (3*h)≠repeatedIndex (2^h) t 0 3:=by
  intro eq
  have z:=periodic_extremal_prefix hf win fx side (n:=0) (h:=h) (k:=3) (i:=0) (by omega) fit
    (by omega) (by omega) (by simpa only [Nat.zero_add,Nat.mul_comm h 3] using eq)
  have bad:=budget_lt_cube big
  simp only [Nat.zero_add,Nat.mul_comm h 3] at z
  omega
#print axioms periodic_extremal_prefix
#print axioms large_initial_cube_excluded
end MinkowskiSeparation.MixedGrowth


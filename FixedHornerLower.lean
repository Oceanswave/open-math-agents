import Mathlib
namespace PowerfulEuclid.HornerBounds
open Finset

def poly (a:ℕ→ℝ) (r:ℝ) (j h:ℕ):ℝ:=∑i∈range h,a (j+i)*r^i
theorem poly_step (a:ℕ→ℝ) (r:ℝ) (j h:ℕ):poly a r j (h+1)=a j+r*poly a r (j+1) h:=by
  rw [poly,Finset.sum_range_succ',poly,Finset.mul_sum]
  simp only [Nat.add_zero,pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show j+(i+1)=j+1+i by omega,pow_succ];ring

def horner (c:ℕ→ℤ) (S lo hi:ℤ) (j:ℕ):ℕ→ℤ
  | 0=>0
  | h+1=>
    let t:=horner c S lo hi (j+1) h
    (c j*S)/(max 1 (j:ℤ)) + (t*(if 0≤t then lo else hi))/S
termination_by structural h=>h

theorem rounded_down (a b:ℤ) (bp:0<b):((a/b:ℤ):ℝ)≤(a:ℝ)/b:=by
  apply (le_div_iff₀ (by exact_mod_cast bp)).mpr
  exact_mod_cast Int.ediv_mul_le a bp.ne'

theorem horner_lower (c:ℕ→ℤ) {S lo hi:ℤ} (sp:0<S) {r:ℝ} (rp:0≤r)
    (low:(lo:ℝ)≤r*S) (high:r*S≤(hi:ℝ)) (j h:ℕ):
    ((horner c S lo hi j h:ℤ):ℝ)≤(S:ℝ)*poly (fun n=>(c n:ℝ)/(max 1 (n:ℝ))) r j h:=by
  induction h generalizing j with
  | zero=>simp [horner,poly]
  | succ h ih=>
    let t:=horner c S lo hi (j+1) h
    have sg:0<(S:ℝ):=by exact_mod_cast sp
    have den:0 < max 1 (j:ℤ):=lt_of_lt_of_le (by decide) (le_max_left ..)
    have A:=rounded_down (c j*S) (max 1 j) den
    have B:=rounded_down (t*(if 0≤t then lo else hi)) S sp
    push_cast at A
    have scale:((t*(if 0≤t then lo else hi):ℤ):ℝ)/(S:ℝ)≤(t:ℝ)*r:=by
      apply (div_le_iff₀ sg).mpr
      split_ifs with pos
      · push_cast; nlinarith only [mul_le_mul_of_nonneg_left low (show 0≤(t:ℝ) by exact_mod_cast pos)]
      · push_cast; nlinarith only [mul_le_mul_of_nonpos_left high (show (t:ℝ)≤0 by exact_mod_cast (le_of_lt (lt_of_not_ge pos)))]
    have rec_: (t:ℝ)*r≤((S:ℝ)*poly (fun n=>(c n:ℝ)/(max 1 (n:ℝ))) r (j+1) h)*r:=
      mul_le_mul_of_nonneg_right (ih (j+1)) rp
    rw [horner,Int.cast_add,poly_step]
    have bound:=add_le_add A (B.trans (scale.trans rec_))
    exact bound.trans_eq (by ring)

#print axioms horner_lower
end PowerfulEuclid.HornerBounds

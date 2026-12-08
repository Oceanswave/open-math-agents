import BirthSuccessiveCriterion
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 CenterGrowth

theorem diatomic_mod_two (d:ℕ) : diatomic d%2=(if d%3=0 then 0 else 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih=>
    by_cases early:d≤2
    · interval_cases d <;> decide +kernel
    let t:=d/2
    have a:=ih t (by dsimp[t];omega)
    have b:=ih (t+1) (by dsimp[t];omega)
    have pm:(2*t)%3=(2*(t%3))%3:=Nat.mul_mod 2 t 3
    have pa:(2*t+1)%3=((2*t)%3+1)%3:=Nat.add_mod (2*t) 1 3
    have pb:(t+1)%3=(t%3+1)%3:=Nat.add_mod t 1 3
    have cases_:t%3=0 ∨ t%3=1 ∨ t%3=2:=by omega
    rcases Nat.mod_two_eq_zero_or_one d with ev|od
    · have eq:d=2*t:=by dsimp[t];omega
      rw [eq,diatomic_even,a]
      rcases cases_ with h|h|h <;> simp [pa,pm,pb,h]
    · have eq:d=2*t+1:=by dsimp[t];omega
      rw [eq,diatomic_odd,Nat.add_mod,a,b]
      rcases cases_ with h|h|h <;> simp [pa,pm,pb,h]

theorem near_image_multiple_three {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (near_ : nextStep f n j≤1) :
    let v:=Orbit.question j (2^n)
    3∣displacementNumerator v.2 v.1 := by
  let v:=Orbit.question j (2^n)
  let D:=displacementNumerator v.2 v.1
  have next:=next_diatomic hf depth odd js near_
  change diatomic D=2^n*displacementNumerator n j at next
  have even:2∣diatomic D:=by rw [next];exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have z:=diatomic_mod_two D
  rw [Nat.mod_eq_zero_of_dvd even] at z
  change 3∣D
  split at z
  · apply Nat.dvd_of_mod_eq_zero;assumption
  · omega

theorem near_image_large_numerator {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j k : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (near_ : nextStep f n j≤1)
    (scale : 2^k≤displacementNumerator n j) (late : 6≤n+k) :
    let v:=Orbit.question j (2^n)
    2^(n+k+2*(n+k)/5)<displacementNumerator v.2 v.1 := by
  let v:=Orbit.question j (2^n)
  let D:=displacementNumerator v.2 v.1
  let m:=n+k
  let a:=m+2*m/5
  have next:=next_diatomic hf depth odd js near_
  change diatomic D=2^n*displacementNumerator n j at next
  have lower:2^m≤diatomic D:=by rw [next];dsimp[m];rw [pow_add];exact Nat.mul_le_mul_left _ scale
  change 2^a<D
  by_contra! small
  have upper:=(coefficient_bound a D small).2
  rw [coefficients_diatomic a D small] at upper
  change diatomic D≤Nat.fib (a+2) at upper
  exact (not_lt_of_ge (lower.trans upper)) (two_fifths_grid m late)

#print axioms near_image_large_numerator
#print axioms near_image_multiple_three
end MinkowskiSeparation.Stern


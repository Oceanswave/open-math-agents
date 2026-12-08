import QuarticSurvival
import Mathlib.Analysis.SpecificLimits.Basic
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

private theorem q_range {p:ℕ} (hp:p.Prime):0 < inversePrime p ∧ inversePrime p < 1:=by
  have one:(1:ℚ)<p:=by exact_mod_cast hp.one_lt
  simp only [inversePrime,inv_pos]
  exact ⟨by linarith,(inv_lt_one₀ (by linarith)).mpr one⟩

theorem mean_four_blocks {p:ℕ} (hp:p.Prime) (odd:p≠2) (h:ℕ):
    let q:=inversePrime p
    let t:=q^(2*h)
    let c:ℚ:=nonsingularRoots p
    truncatedMean p (4*h)=(1-t)/(1-q^2)*(4*q^2+c*q-c*q^3*t):=by
  dsimp only
  let q:=inversePrime p
  have sq:1-q^2≠0:=by have a:=q_range hp;change 0<q ∧ q<1 at a;nlinarith [a.1,a.2,sq_nonneg (q-1),mul_self_lt_mul_self a.1.le a.2]
  change truncatedMean p (4*h)=(1-q^(2*h))/(1-q^2)*_
  induction h with
  | zero=>simp [truncatedMean]
  | succ h ih=>
    rw [Nat.mul_succ,mean_step_odd hp odd,ih]
    simp only [show inversePrime p=q from rfl]
    rw [Nat.mul_succ,show 4*h+4=2*h+(2*h)+4 by omega]
    simp only [pow_add]
    field_simp
    ring

theorem mean_two_blocks (h:ℕ):truncatedMean 2 (4*h)=(5/3:ℚ)*(1-(1/4:ℚ)^h):=by
  induction h with
  | zero=>norm_num [truncatedMean]
  | succ h ih=>rw [Nat.mul_succ,mean_step_two,ih,pow_succ];ring

theorem mean_mono (p:ℕ):Monotone (truncatedMean p):=by
  apply monotone_nat_of_le_succ
  intro n
  simp only [truncatedMean,le_add_iff_nonneg_right,survival]
  positivity

private theorem of_four {u:ℕ→ℚ} {v:ℚ} (mono:Monotone u)
    (lim:Tendsto (fun h:ℕ=>u (4*h)) atTop (𝓝 v)):Tendsto u atTop (𝓝 v):=by
  have a:Tendsto (fun n:ℕ=>n/4) atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    exact eventually_atTop.mpr ⟨4*k,fun n hn=>by omega⟩
  have b:Tendsto (fun n:ℕ=>n/4+1) atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    exact eventually_atTop.mpr ⟨4*k,fun n hn=>by omega⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (lim.comp a) (lim.comp b)
    (fun n=>mono (by dsimp;omega)) (fun n=>mono (by dsimp;omega))

theorem mean_odd_limit {p:ℕ} (hp:p.Prime) (odd:p≠2):
    Tendsto (truncatedMean p) atTop (𝓝 ((4+(nonsingularRoots p:ℚ)*(p:ℚ))/((p:ℚ)^2-1))):=by
  let q:=inversePrime p
  have a:=q_range hp
  change 0<q ∧ q<1 at a
  have small:q^2<1:=by nlinarith only [mul_self_lt_mul_self a.1.le a.2]
  have sq:1-q^2≠0:=by linarith
  have z:Tendsto (fun h:ℕ=>q^(2*h)) atTop (𝓝 0):=by
    simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) small
  have lim:Tendsto (fun h:ℕ=>(1-q^(2*h))/(1-q^2)*(4*q^2+(nonsingularRoots p:ℚ)*q-(nonsingularRoots p:ℚ)*q^3*q^(2*h))) atTop
      (𝓝 ((1-0)/(1-q^2)*(4*q^2+(nonsingularRoots p:ℚ)*q-(nonsingularRoots p:ℚ)*q^3*0))):=
    ((tendsto_const_nhds.sub z).div_const _).mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul z))
  apply of_four (mean_mono p)
  simp_rw [mean_four_blocks hp odd]
  have pos:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
  have one:(1:ℚ)<p:=by exact_mod_cast hp.one_lt
  have den:(p:ℚ)^2-1≠0:=by nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℚ)≤1) one]
  convert lim using 2
  simp only [q,inversePrime,sub_zero,mul_zero,div_eq_mul_inv,one_mul] at *
  field_simp

theorem mean_two_limit:Tendsto (truncatedMean 2) atTop (𝓝 (5/3:ℚ)):=by
  apply of_four (mean_mono 2)
  simp_rw [mean_two_blocks]
  have z:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ)≤1/4) (by norm_num : (1/4:ℚ)<1)
  simpa using (tendsto_const_nhds (x:=(5/3:ℚ))).mul ((tendsto_const_nhds (x:=(1:ℚ))).sub z)

#print axioms mean_four_blocks
#print axioms mean_two_blocks
#print axioms mean_odd_limit
#print axioms mean_two_limit
end PowerfulEuclid.EqualityCase


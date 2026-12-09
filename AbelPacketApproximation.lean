import AbelSquareCutoff
import ReflectedTwistLimits
namespace PowerfulEuclid.RadialLimits
open Filter Finset Topology ZMod PowerfulEuclid.TwistSymbols

theorem finite_plus_tail {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) (m:ℕ):
    (∑n∈range (length m),damped a m n)+(∑'n,tail a m n)=∑'n,damped a m n:=by
  let finite:=fun n=>if n<length m then damped a m n else 0
  have prefix_:HasSum finite (∑n∈range (length m),damped a m n):=by
    have hs:HasSum finite (∑n∈range (length m),finite n):=hasSum_sum_of_ne_finset_zero (s:=range (length m)) (f:=finite) (fun i hi=>by simpa [finite,mem_range] using (if_neg (show ¬i<length m by simpa only [mem_range] using hi):finite i=0))
    convert hs using 1
    apply Finset.sum_congr rfl
    intro i hi;simp [finite,mem_range.mp hi]
  have bound:Summable (fun n:ℕ=>(C*((2*(k+2)).factorial:ℝ))*((n:ℝ)^2)⁻¹):=
    (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).mul_left _
  have rest:=bound.of_norm_bounded (tail_bound cpos poly m)
  have eq:∀n,damped a m n=finite n+tail a m n:=by
    intro n;by_cases hn:n<length m <;> simp [finite,tail,hn]
  exact ((prefix_.add rest.hasSum).congr_fun eq).tsum_eq.symm

noncomputable def cuspSeries {b:ℕ} [NeZero b] (a:ℕ→ℂ) (m:ℕ) (j:ZMod b):ℂ:=
  ∑'n,damped (fun n=>a n*stdAddChar ((n:ZMod b)*j)) m n

theorem cutoff_error {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) {b:ℕ} [NeZero b] (j:ZMod b):
    Tendsto (fun m=>cuspSeries a m j-packet (damped a m) (length m) j) atTop (𝓝 0):=by
  let v:=fun n:ℕ=>a n*stdAddChar ((n:ZMod b)*j)
  have norm (n):‖v n‖=‖a n‖:=by simp [v,ZMod.stdAddChar_apply,Circle.norm_coe]
  have pl (n:ℕ) (p:0<n):‖v n‖≤C*(n:ℝ)^k:=(norm n).trans_le (poly n p)
  apply (tail_tends_to_zero cpos pl).congr
  intro m
  have prefix_: (∑n∈range (length m),damped v m n)=packet (damped a m) (length m) j:=by
    apply Finset.sum_congr rfl
    intro n _;dsimp [v,damped];ring
  have e:=finite_plus_tail cpos pl m
  rw [prefix_] at e
  exact eq_sub_of_add_eq' e

theorem reflected_cutoff {a:ℕ→ℂ} {C:ℝ} (cpos:0≤C) {k:ℕ}
    (poly:∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) {b:ℕ} [NeZero b] (j:ZMod b) {z:ℂ}
    (full:Tendsto (fun m=>plusPart (cuspSeries a m) j) atTop (𝓝 z)):
    Tendsto (fun m=>plusPart (packet (damped a m) (length m)) j) atTop (𝓝 z):=by
  have err:=((cutoff_error cpos poly j).add (cutoff_error cpos poly (-j))).div_const (2:ℂ)
  have h:=full.sub err
  simpa only [zero_add,zero_div,sub_zero] using h.congr (fun m=>by dsimp [plusPart];ring)
#print axioms finite_plus_tail
#print axioms cutoff_error
#print axioms reflected_cutoff
end PowerfulEuclid.RadialLimits

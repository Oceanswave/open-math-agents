import QuarticLargeSquareBound
import Mathlib.NumberTheory.Chebyshev
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology
noncomputable section

def primeProportion (n:ℕ):ℝ:=(n.primeCounting:ℝ)/(n:ℝ)

theorem prime_proportion_zero:Tendsto primeProportion atTop (𝓝 0):=by
  have growth:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have upper:Tendsto (fun n:ℕ=>(Real.log 4+1)/Real.log (n:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop growth
  have bnd:=tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall (fun n=>by unfold primeProportion;positivity)
  · filter_upwards [bnd,eventually_ge_atTop 1] with n h hn
    rw [Nat.floor_natCast] at h
    unfold primeProportion
    apply (div_le_iff₀ (by exact_mod_cast (by omega : 0<n) : (0:ℝ)<n)).mpr
    exact h.trans_eq (by ring)

def primeTailError (H:ℕ):ℝ:=4*primeProportion H+8*primeProportion (2*H^2)

theorem prime_tail_error_zero:Tendsto primeTailError atTop (𝓝 0):=by
  have big:Tendsto (fun H:ℕ=>2*H^2) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with h hk h1
    exact hk.trans (by nlinarith only [Nat.mul_le_mul_left h h1,Nat.zero_le (h^2)])
  have a:=prime_proportion_zero.const_mul (4:ℝ)
  have b:=(prime_proportion_zero.comp big).const_mul (8:ℝ)
  change Tendsto (fun H:ℕ=>4*primeProportion H+8*primeProportion (2*H^2)) atTop (𝓝 0)
  simpa [primeTailError,Function.comp_def] using a.add b

theorem conditional_square_tail (B H:ℕ) (bp:0<B) (hp:0<H):
    conditionalFraction (largePrimeSquare B) H ≤ 16/(B:ℝ)+4*primeTailError H:=by
  have h:=square_tail_bound B H bp
  have cap:=primitive_box_lower H
  let D:ℝ:=Nat.card (Census H primitivePositive)
  have hr:0<(H:ℝ):=by exact_mod_cast hp
  have dp:0<D:=by change 0<(Nat.card (Census H primitivePositive):ℝ);nlinarith only [cap,pow_pos hr 2]
  let U:ℝ:=4/(B:ℝ)+primeTailError H
  have u0:0≤U:=by dsimp [U,primeTailError,primeProportion];positivity
  have eq:((2*H^2:ℕ):ℝ)=2*(H:ℝ)^2:=by push_cast;rfl
  have scaled:U*(H:ℝ)^2=4*(H:ℝ)^2/(B:ℝ)+4*H*H.primeCounting+4*(2*H^2).primeCounting:=by
    dsimp [U,primeTailError,primeProportion];rw [eq]
    field_simp [hr.ne'];ring
  change (Nat.card (squareTailBox B H):ℝ)/D≤_
  apply (div_le_iff₀ dp).mpr
  rw [←scaled] at h
  have more:=mul_le_mul_of_nonneg_left cap u0
  change U*(H:ℝ)^2≤U*(4*D) at more
  exact (h.trans more).trans_eq (by dsimp [U];ring)

theorem eventual_square_tail (B:ℕ) (bp:0<B) {ε:ℝ} (ep:0<ε):
    ∀ᶠ H:ℕ in atTop,conditionalFraction (largePrimeSquare B) H<16/(B:ℝ)+ε:=by
  have decay:=prime_tail_error_zero.const_mul (4:ℝ)
  have small:∀ᶠ H:ℕ in atTop,4*primeTailError H<ε:=decay.eventually_lt_const (by simpa using ep)
  filter_upwards [small,eventually_ge_atTop 1] with H sm pos
  exact (conditional_square_tail B H bp pos).trans_lt (by linarith only [sm])

#print axioms prime_proportion_zero
#print axioms conditional_square_tail
#print axioms eventual_square_tail
end
end PowerfulEuclid.EqualityCase

